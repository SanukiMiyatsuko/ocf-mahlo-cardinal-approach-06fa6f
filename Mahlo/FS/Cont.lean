import Mahlo.FS.BachA2

/-! 基本列の連続性：共終数が正則項の列 `t[·]` は、極限の添字 `ξ` で連続（`x < t[ξ]` なら、ある `η < ξ` で
`x < t[η]`）。

ここでは連続性の定義と、和についての補題を置く。 -/

namespace MahloOCF.FS

open Tm

/-- 添字 `ξ` での連続性：`x < f ξ` なら、ある `η < ξ` で `x < f η` -/
def ContAt (f : Tm → Tm) (ξ : Tm) : Prop :=
  ∀ x, WNF x → Lt x (f ξ) → ∃ η, WNF η ∧ Lt η ξ ∧ Lt x (f η)

/-! ### 和 -/

/-- 加数の並び `L ++ y` の間：`L ≤ Z < L ++ y` なら `Z = L ++ w`（`w < y`） -/
theorem between_list {L : List Tm} {Z y : Tm} (hZ : WNF Z) (hy : WNF y)
    (hN : NFL (L ++ summands y)) (h1 : Le (ofSummands L) Z) (h2 : Lt Z (ofSummands (L ++ summands y))) :
    ∃ w, Z = ofSummands (L ++ summands w) ∧ WNF w ∧ Lt w y := by
  have hLN : NFL L := nfl_append_left hN
  have hLp := summands_ofSummands L (nfl_principal hLN)
  have hNp := summands_ofSummands (L ++ summands y) (nfl_principal hN)
  have hZs := nfl_summands hZ
  by_cases hL0 : L = []
  · subst hL0
    refine ⟨Z, ?_, hZ, ?_⟩
    · simp only [List.nil_append]; exact (ofSummands_summands Z hZ).symm
    · simpa [ofSummands_summands y hy] using h2
  · obtain ⟨pre, R, rfl⟩ : ∃ pre R, L = pre ++ [R] :=
      ⟨_, _, (List.dropLast_concat_getLast hL0).symm⟩
    have h1' : cmpList (summands Z) (pre ++ [R]) ≠ .lt := by
      intro h
      apply not_lt_of_leY (wnf_ofSummands hLN) hZ h1
      unfold Lt; rw [cmp_eq, hLp]; exact h
    have h2' : cmpList (summands Z) (pre ++ R :: summands y) = .lt := by
      have := h2; unfold Lt at this; rw [cmp_eq, hNp] at this; simpa using this
    have hq : ∀ x, x ∈ pre ++ R :: summands y → WNF x ∧ isPrincipal x = true := by
      intro x hx
      exact hN.1 x (by simpa using hx)
    obtain ⟨l', hl'⟩ := prefix_of_between pre R (summands y) (summands Z) hq hZs.1 h1' h2'
    have hZl : summands Z = (pre ++ [R]) ++ l' := by rw [hl']; simp
    have hNZ : NFL ((pre ++ [R]) ++ l') := by rw [← hZl]; exact hZs
    have hl'N : NFL l' := nfl_append_right hNZ
    have hsw := summands_ofSummands l' (nfl_principal hl'N)
    refine ⟨ofSummands l', ?_, wnf_ofSummands hl'N, ?_⟩
    · rw [hsw, ← hZl, ofSummands_summands Z hZ]
    · unfold Lt
      rw [cmp_eq, hsw]
      have := h2'
      rw [hl', show pre ++ R :: l' = (pre ++ [R]) ++ l' by simp,
        show pre ++ R :: summands y = (pre ++ [R]) ++ summands y by simp, cmpList_append_same] at this
      exact this

/-- `x < H ⊕ y` なら `x < H`・`x = H`、または `x ≤ H ⊕ w`（`w < y`） -/
theorem lt_oadd_cases {H y x : Tm} (hH : WNF H) (hy : WNF y) (hx : WNF x) (hlt : Lt x (oadd H y)) :
    Lt x H ∨ x = H ∨ ∃ w, WNF w ∧ Lt w y ∧ Le x (oadd H w) := by
  cases hs : summands y with
  | nil =>
    rw [eq_zero_of_summands_nil hs, oadd_zero] at hlt
    exact Or.inl hlt
  | cons h r =>
    have hX := nfl_summands hH
    have hY := nfl_summands hy
    obtain ⟨L, hL⟩ : ∃ L, L = (summands H).takeWhile (fun s => leB h s) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = (summands H).dropWhile (fun s => leB h s) := ⟨_, rfl⟩
    have hHLD : summands H = L ++ D := by rw [hL, hD]; exact (List.takeWhile_append_dropWhile).symm
    have hLN : NFL L := hL ▸ nfl_takeWhile _ hX
    have hN : NFL (L ++ summands y) := by
      rw [hs] at hY ⊢
      exact nfl_append hLN hY (fun a b ha hb => by
        simp only [List.head?_cons, Option.some.injEq] at hb
        rw [← hb]; exact leB_iff.mp (takeWhile_getLast (hL ▸ ha)))
    have he := oadd_eq_ofSummands hH hy hs
    rw [← hL] at he
    have hLF : WNF (ofSummands L) := wnf_ofSummands hLN
    -- `L ≤ H`
    have hLH : Le (ofSummands L) H := by
      apply le_of_ne_gtY hLF hH
      rw [cmp_eq, summands_ofSummands L (nfl_principal hLN), hHLD]
      have := cmpList_append_same L [] D
      rw [List.append_nil] at this
      rw [this]
      cases D <;> simp [cmpList_nil_nil, cmpList_nil_cons]
    rcases triY hx hLF with h1 | e1 | h1
    · exact Or.inl (lt_of_lt_of_leY hx hLF hH h1 hLH)
    · subst e1
      rcases hLH with e | h2
      · exact Or.inr (Or.inl e)
      · exact Or.inl h2
    · rw [he] at hlt
      obtain ⟨w, rfl, hw, hwy⟩ := between_list hx hy hN (Or.inr h1) hlt
      refine Or.inr (Or.inr ⟨w, hw, hwy, ?_⟩)
      cases hsw : summands w with
      | nil =>
        exfalso
        rw [hsw, List.append_nil] at h1
        exact Lt.irrefl _ h1
      | cons hw' rw' =>
        -- 先頭 `hw' ≤ h`
        have hhh : cmpP hw' h ≠ .gt := head_le_of_lt hsw hs hwy
        have hWF := nfl_summands hw
        have hall : ∀ a, a ∈ L → leB hw' a = true := by
          intro a ha
          have ha' := leB_iff.mp (mem_takeWhile_imp (hL ▸ ha))
          have haF := (hLN.1 a ha).1
          have hhF := (summands_WNF y hy h (by rw [hs]; exact List.mem_cons_self)).1
          have hwF := (summands_WNF w hw hw' (by rw [hsw]; exact List.mem_cons_self)).1
          apply leB_iff.mpr
          have e1 : cmp h a ≠ .gt := ha'
          have e2 : cmp hw' h ≠ .gt := by
            rw [cmp_principal (summands_WNF w hw hw' (by rw [hsw]; exact List.mem_cons_self)).2
              (summands_WNF y hy h (by rw [hs]; exact List.mem_cons_self)).2]
            exact hhh
          exact ne_gt_of_le (le_transY hwF hhF haF (le_of_ne_gtY hwF hhF e2) (le_of_ne_gtY hhF haF e1))
        have heW := oadd_eq_ofSummands hH hw hsw
        rw [hHLD, takeWhile_append_of_all D hall] at heW
        obtain ⟨D', hD'⟩ : ∃ D', D' = D.takeWhile (fun s => leB hw' s) := ⟨_, rfl⟩
        rw [← hD'] at heW
        rw [← hsw, heW]
        have hNW : NFL ((L ++ D') ++ summands w) := by
          have := wnf_oadd hH hw
          rw [heW] at this
          have h3 := nfl_summands this
          rwa [summands_ofSummands _ (fun s hs' => by
            rcases List.mem_append.mp hs' with hs' | hs'
            · rcases List.mem_append.mp hs' with hs' | hs'
              · exact (hLN.1 s hs').2
              · have hs2 : s ∈ D := (List.takeWhile_sublist _).subset (hD' ▸ hs')
                have hs3 : s ∈ summands H := by rw [hHLD]; exact List.mem_append_right _ hs2
                exact (hX.1 s hs3).2
            · exact (hWF.1 s hs').2)] at h3
        have hN1 : NFL (L ++ summands w) := by
          have := wnf_oadd (wnf_ofSummands hLN) hw
          exact nfl_append hLN hWF (fun a b ha hb => by
            rw [hsw] at hb
            simp only [List.head?_cons, Option.some.injEq] at hb
            rw [← hb]
            exact leB_iff.mp (hall a (List.mem_of_getLast? ha)))
        have hD'W : NFL (D' ++ summands w) := by
          rw [List.append_assoc] at hNW; exact nfl_append_right hNW
        have key := le_ofSummands_prepend hD'W
        rw [ofSummands_summands w hw] at key
        apply le_of_ne_gtY (wnf_ofSummands hN1) (wnf_ofSummands hNW)
        rw [cmp_eq, summands_ofSummands _ (nfl_principal hN1), summands_ofSummands _ (nfl_principal hNW),
          List.append_assoc, cmpList_append_same]
        have := ne_gt_of_le key
        rwa [cmp_eq, summands_ofSummands _ (nfl_principal hD'W)] at this

/-- 和 `H ⊕ f(·)` は `f` の連続性を保つ -/
theorem contAt_oadd {H : Tm} {f : Tm → Tm} {ξ : Tm} (hH : WNF H) (hξ : WNF ξ)
    (hlim : isLimIdx ξ = true) (hf : ∀ η, WNF η → Le η ξ → WNF (f η))
    (hmono : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Le η ξ → Lt (f ζ) (f η))
    (hc : ContAt f ξ) : ContAt (fun η => oadd H (f η)) ξ := by
  have hl := (isLimIdx_iff ξ).mp hlim
  have hξ0 : ξ ≠ .zero := fun e => hl (Or.inl e)
  have h0ξ : Lt .zero ξ := zero_lt hξ0
  have h1ξ : Lt (succT .zero) ξ := succT_lt_lim WNF.zero hξ h0ξ hl
  have h1F : WNF (succT .zero) := succT_WNF WNF.zero
  intro x hx hlt
  have hfξ := hf ξ hξ (Le.refl _)
  rcases lt_oadd_cases hH hfξ hx hlt with h | rfl | ⟨w, hw, hwy, hle⟩
  · have hf0 := hf .zero WNF.zero (Or.inr h0ξ)
    exact ⟨.zero, WNF.zero, h0ξ, lt_of_lt_of_leY hx hH (wnf_oadd hH hf0) h (le_oadd_leftW hH hf0)⟩
  · have hf1 := hf _ h1F (Or.inr h1ξ)
    have hf0 := hf .zero WNF.zero (Or.inr h0ξ)
    have h01 := hmono .zero _ WNF.zero h1F (lt_succT _) (Or.inr h1ξ)
    have hne : f (succT .zero) ≠ .zero := by
      intro e; rw [e] at h01; exact not_lt_zero _ h01
    exact ⟨_, h1F, h1ξ, lt_oadd_left hx hf1 hne⟩
  · obtain ⟨η, hη, hηξ, hwη⟩ := hc w hw hwy
    have hfη := hf η hη (Or.inr hηξ)
    exact ⟨η, hη, hηξ, lt_of_le_of_ltY hx (wnf_oadd hH hw) (wnf_oadd hH hfη) hle
      (oadd_lt_oadd hH hw hfη hwη)⟩

/-- 恒等写像は極限で連続 -/
theorem contAt_id {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) : ContAt (fun η => η) ξ := by
  have hl := (isLimIdx_iff ξ).mp hlim
  intro x hx hlt
  exact ⟨succT x, succT_WNF hx, succT_lt_lim hx hξ hlt hl, lt_succT x⟩

end MahloOCF.FS
