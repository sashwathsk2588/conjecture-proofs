import ConjectureProofs.Combinators.Min.ClaimsSound

/-!
# Soundness of `Cert.check`

If `c.check rl = true`, every term with at most `c.N` leaves is weakly normalising for
`RStep rl.rho`. Induction on the number of leaves, through the (pruned) tables.
-/

namespace SoleCombinator.Min
open Term Relation
open SoleCombinator.S4 (Tr)

namespace Cert

/-- The induction invariant at size `i`: `t` reduces to a normal form `n` with at most four
spine arguments, and when `n` is relevant at size `i` it is denoted by an entry of table `i`. -/
def Inv (rl : Rl) (c : Cert) (i : ℕ) (t : Term) : Prop :=
  ∃ n, ReflTransGen (RStep rl.rho) t n ∧ Normal (RStep rl.rho) n ∧ spineLen n ≤ 4 ∧
    (c.relevant i (spineLen n) = true →
      ∃ p r, (c.tabs.get i).bind (·.get p) = some r ∧ c.store.denote r = n ∧
        c.store.tag r = spineLen n)

private theorem allBelow_get {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

private theorem pairOK_of_check {rl : Rl} {c : Cert} (h : c.check rl = true) {i j : ℕ}
    (h2 : 2 ≤ i) (hi : i ≤ c.N) (hj : 1 ≤ j) (hji : j < i) : c.pairOK i j = true := by
  simp only [check, Bool.and_eq_true] at h
  have h4 : c.pairsOK = true := h.2
  unfold pairsOK at h4
  have h5 := allBelow_get h4 i (by omega)
  simp only [Bool.or_eq_true, Nat.ble_eq] at h5
  rcases h5 with h1 | h1
  · omega
  · have h6 := allBelow_get h1 j hji
    simp only [Bool.or_eq_true, Nat.beq_eq] at h6
    rcases h6 with h1 | h1
    · omega
    · exact h1

private theorem pairOK_unpack {c : Cert} {i j : ℕ} (h : c.pairOK i j = true) :
    ∃ tj tk ti rij, c.tabs.get j = some tj ∧ c.tabs.get (i - j) = some tk ∧
      c.tabs.get i = some ti ∧ (c.res.get i).bind (·.get j) = some rij ∧
      tj.all (c.pairBody i tk ti rij) = true := by
  unfold pairOK at h
  split at h
  · rename_i tj tk ti rij h1 h2 h3 h4
    exact ⟨tj, tk, ti, rij, h1, h2, h3, h4, h⟩
  · simp at h

/-- Every term with `i ≤ N` leaves satisfies the invariant. Strong induction on `i`:
`X` is entry `0` of table `1` (`tab1OK`). For `u b` with `j + (i - j)` leaves, take the normal
forms `n_u`, `n_b` from the induction hypothesis, and let `s = spineLen n_u`.
* If `n_u` is not relevant at `j`, then `s < 4` and `n_u n_b` is not relevant at `i`: it is
  itself the normal form (`normal_app`).
* Otherwise `n_u = ⟦U⟧` for an entry `U` of table `j`. If `pairBody` skips `U`, as above.
  If not, `i - j ≤ N - 5` (from `spineLen_succ_le_leaves`: `j ≥ s + 1`), so `n_b` is relevant
  at `i - j` and `n_b = ⟦B⟧` for an entry `B`; `entryOK` names a claim `⟦U⟧ ⟦B⟧ →* ⟦R⟧`
  (`claims_sound`) with `R` tagged normal (`tag_sound`) and, if relevant, in table `i`. -/
theorem tables_sound {rl : Rl} {c : Cert} (h : c.check rl = true) :
    ∀ i, 1 ≤ i → i ≤ c.N → ∀ t, leaves t = i → Inv rl c i t := by
  have hwf : c.store.wf = true := by
    simp only [check, Bool.and_eq_true] at h; exact h.1.1.1
  have hcl : c.claims.all (c.checkClaim rl) = true := by
    simp only [check, Bool.and_eq_true] at h; exact h.1.1.2
  have htab : c.tab1OK = true := by
    simp only [check, Bool.and_eq_true] at h; exact h.1.2
  have hCS := claims_sound hwf hcl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi1 hiN t ht
  by_cases hi : i = 1
  · subst hi
    have : t = X := leaves_eq_one ht
    subst this
    refine ⟨X, ReflTransGen.refl, (fun u (hu : RStep rl.rho X u) => by cases hu),
      by simp [spineLen], fun _ => ?_⟩
    unfold tab1OK at htab
    cases hg : (c.tabs.get 1).bind (·.get 0) with
    | none => simp [hg] at htab
    | some r =>
      rw [hg] at htab
      cases hn : c.store.node r with
      | x => exact ⟨0, r, hg, MStore.denote_x hn, by simp [MStore.tag, hn, spineLen]⟩
      | app f a tg => simp [hn] at htab
  · obtain ⟨u, b, rfl⟩ : ∃ u b, t = u ⬝ b := by
      cases t with
      | X => simp [leaves] at ht; omega
      | app u b => exact ⟨u, b, rfl⟩
    simp only [leaves] at ht
    have hu1 := leaves_pos u
    have hb1 := leaves_pos b
    obtain ⟨nu, hu, hnu, hsu, hru⟩ := ih (leaves u) (by omega) hu1 (by omega) u rfl
    obtain ⟨nb, hb, hnb, hsb, hrb⟩ := ih (leaves b) (by omega) hb1 (by omega) b rfl
    have hred : ReflTransGen (RStep rl.rho) (u ⬝ b) (nu ⬝ nb) := rt_app hu hb
    have hlu := spineLen_succ_le_leaves hu hsu
    -- vacuous case: the product is normal and irrelevant at `i`
    have vac : spineLen nu < 4 → c.relevant i (spineLen nu + 1) = false →
        Inv rl c i (u ⬝ b) := by
      intro hs4 hirr
      refine ⟨nu ⬝ nb, hred, normal_app hnu hnb hs4, by simp [spineLen]; omega, fun hr => ?_⟩
      have : spineLen (nu ⬝ nb) = spineLen nu + 1 := rfl
      rw [this] at hr
      rw [hirr] at hr
      exact absurd hr (by simp)
    by_cases hrel : c.relevant (leaves u) (spineLen nu) = true
    · obtain ⟨pU, U, hpU, hdU, htU⟩ := hru hrel
      obtain ⟨tj, tk, ti, rij, hj, hk, hti, hr, hall⟩ :=
        pairOK_unpack (pairOK_of_check h (i := i) (j := leaves u) (by omega) hiN hu1 (by omega))
      have hk' : i - leaves u = leaves b := by omega
      rw [hk'] at hk
      have hpU' : tj.get pU = some U := by rw [hj] at hpU; simpa using hpU
      have hbody := S4.Tr.all_get hall hpU'
      unfold pairBody at hbody
      by_cases hskip : (Nat.blt (c.store.tag U) 4 && !c.relevant i (c.store.tag U + 1)) = true
      · simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hskip
        rw [htU] at hskip
        exact vac hskip.1 hskip.2
      · have hskip' : (Nat.blt (c.store.tag U) 4 && !c.relevant i (c.store.tag U + 1)) = false := by
          simpa using hskip
        rw [hskip', Bool.false_or] at hbody
        have hnsk : ¬ (spineLen nu < 4 ∧ c.relevant i (spineLen nu + 1) = false) := by
          intro hc
          apply hskip
          rw [htU]
          simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true']
          exact hc
        -- the argument size is at most `N - 5`
        have hkN : leaves b + 5 ≤ c.N := by
          by_cases h4 : spineLen nu < 4
          · have h5 : ¬ c.relevant i (spineLen nu + 1) = false := fun hh => hnsk ⟨h4, hh⟩
            have h5' : c.relevant i (spineLen nu + 1) = true := by simpa using h5
            simp only [relevant, Nat.ble_eq] at h5'
            omega
          · omega
        have hrelb : c.relevant (leaves b) (spineLen nb) = true := by
          simp only [relevant, Nat.ble_eq]; omega
        obtain ⟨pB, B, hpB, hdB, htB⟩ := hrb hrelb
        cases hrow : rij.get pU with
        | none => rw [hrow] at hbody; simp at hbody
        | some row =>
          rw [hrow] at hbody
          simp only at hbody
          have hpB' : tk.get pB = some B := by rw [hk] at hpB; simpa using hpB
          have hent := S4.Tr.all_get hbody hpB'
          unfold entryOK at hent
          cases hrp : row.get pB with
          | none => rw [hrp] at hent; simp at hent
          | some kp =>
            obtain ⟨kk, pR⟩ := kp
            rw [hrp] at hent
            simp only at hent
            cases hcl' : c.claims.get kk with
            | none => rw [hcl'] at hent; simp at hent
            | some cl =>
              rw [hcl'] at hent
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hent
              obtain ⟨⟨⟨hcu, hcb⟩, hcr4⟩, hcrel⟩ := hent
              have hsem := hCS kk cl hcl'
              unfold Sem at hsem
              rw [hcu, hcb, hdU, hdB] at hsem
              obtain ⟨hlen, hnorm⟩ := MStore.tag_sound hwf rl.rho hcr4
              refine ⟨c.store.denote cl.r, hred.trans hsem, hnorm, by omega, fun hrr => ?_⟩
              rw [hlen] at hrr
              rw [hrr] at hcrel
              simp only [Bool.not_true, Bool.false_or] at hcrel
              cases hget : ti.get pR with
              | none => rw [hget] at hcrel; simp at hcrel
              | some r' =>
                rw [hget] at hcrel
                simp only [Nat.beq_eq] at hcrel
                refine ⟨pR, r', ?_, ?_, ?_⟩
                · rw [hti]; simpa using hget
                · rw [hcrel]
                · rw [hcrel, hlen]
    · have hrel' : c.relevant (leaves u) (spineLen nu) = false := by simpa using hrel
      have hnr : ¬ (5 + leaves u ≤ c.N + spineLen nu) := by
        intro hc
        apply hrel
        simp only [relevant, Nat.ble_eq]; exact hc
      have hs4 : spineLen nu < 4 := by omega
      apply vac hs4
      apply Bool.eq_false_iff.mpr
      intro hc
      simp only [relevant, Nat.ble_eq] at hc
      omega

/-- **Soundness.** A passing certificate makes every term with at most `N` leaves weakly
normalising: `tables_sound` at `i = leaves t`. -/
theorem wn_of_check {rl : Rl} {c : Cert} (h : c.check rl = true) {t : Term}
    (ht : leaves t ≤ c.N) : WN (RStep rl.rho) t := by
  obtain ⟨n, h1, h2, -, -⟩ := tables_sound h (leaves t) (leaves_pos t) ht t rfl
  exact ⟨n, h1, h2⟩

end Cert
end SoleCombinator.Min
