import Mahlo.FS.Arith

/-! `C(g, d)` への所属（`inC`）と和・自然な和・倍・後者。

この系では `1 = Ψ_{Ω_0}(0)` なので、`1 ∈ C(g, d)` は `0 < g` か `1 < d` のときだけ（`inC_one`）。 -/

namespace MahloOCF.FS

open Tm

theorem inC_ofSummands {g d : Tm} : ∀ l : List Tm,
    inC (ofSummands l) g d = true ↔ ∀ x, x ∈ l → inC x g d = true
  | [] => by simp [ofSummands, inC_zero]
  | [a] => by simp [ofSummands]
  | a :: b :: rest => by
    show inC (.plus a (ofSummands (b :: rest))) g d = true ↔ _
    rw [inC_plus, Bool.and_eq_true, inC_ofSummands (b :: rest)]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ x (rfl | hx)
      · exact h1
      · exact h2 x hx
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem inC_iff_summandsW {t g d : Tm} (ht : WNF t) :
    inC t g d = true ↔ ∀ x, x ∈ summands t → inC x g d = true := by
  have := inC_ofSummands (g := g) (d := d) (summands t)
  rwa [ofSummands_summands t ht] at this

theorem inC_oadd {x y g d : Tm} (hx : WNF x) (hy : WNF y) (h1 : inC x g d = true)
    (h2 : inC y g d = true) : inC (oadd x y) g d = true := by
  rw [inC_iff_summandsW (wnf_oadd hx hy)]
  rw [inC_iff_summandsW hx] at h1
  rw [inC_iff_summandsW hy] at h2
  intro s hs
  cases hsy : summands y with
  | nil =>
    rw [eq_zero_of_summands_nil hsy, oadd_zero] at hs
    exact h1 s hs
  | cons h r =>
    have hX := nfl_summands hx
    have hY := nfl_summands hy
    rw [summands_oadd hsy (nfl_principal hX) (nfl_principal hY)] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h1 s ((List.takeWhile_sublist _).subset hs)
    · exact h2 s hs

theorem inC_nsum {x y g d : Tm} (hx : WNF x) (hy : WNF y) (h1 : inC x g d = true)
    (h2 : inC y g d = true) : inC (nsum x y) g d = true := by
  unfold nsum
  rw [inC_ofSummands]
  rw [inC_iff_summandsW hx] at h1
  rw [inC_iff_summandsW hy] at h2
  intro s hs
  rcases mem_merge hs with hs | hs
  · exact h1 s hs
  · exact h2 s hs

theorem inC_mulNat {x g d : Tm} (h : inC x g d = true) (n : Nat) : inC (mulNat x n) g d = true := by
  unfold mulNat
  rw [inC_ofSummands]
  intro s hs
  rw [List.eq_of_mem_replicate hs]
  exact h

/-- `1 ∈ C(g, d)` ⟺ `1 < d` か `0 < g` -/
theorem inC_one_iff {g d : Tm} : inC one g d = true ↔ Lt one d ∨ Lt .zero g := by
  rw [one, inC_psi_iff, inC_om, inC_zero]
  simp

theorem inC_one {g d : Tm} (hg : g ≠ .zero) : inC one g d = true :=
  inC_one_iff.mpr (Or.inr (zero_lt hg))

theorem inC_succT {g d : Tm} (h1 : inC one g d = true) :
    ∀ {z : Tm}, inC z g d = true → inC (succT z) g d = true
  | .zero, _ => h1
  | .plus a b, h => by
    rw [inC_plus, Bool.and_eq_true] at h
    show inC (.plus a (succT b)) g d = true
    rw [inC_plus, Bool.and_eq_true]
    exact ⟨h.1, inC_succT h1 h.2⟩
  | .M _, h | .Om _, h | .Xi _ _, h | .Psi _ _, h => by
    show inC (.plus _ one) g d = true
    rw [inC_plus, Bool.and_eq_true]
    exact ⟨h, h1⟩

/-- 和の接頭辞の所属 -/
theorem inC_of_mem_summands {t g d s : Tm} (ht : WNF t) (h : inC t g d = true)
    (hs : s ∈ summands t) : inC s g d = true :=
  (inC_iff_summandsW ht).mp h s hs

/-- `a < y + 1` なら `a ≤ y` -/
theorem le_of_lt_succT {a y : Tm} (ha : WNF a) (hy : WNF y) (h : Lt a (succT y)) : Le a y := by
  apply le_of_not_ltY hy ha
  intro hya
  exact not_lt_of_leY (succT_WNF hy) ha (succT_leY hy ha hya) h


/-! ### `omOf`（`Ω_z`、`z` が `Ω` の不動点なら `z` 自身） -/

theorem wnf_omOf {x : Tm} (hx : WNF x) : WNF (omOf x) := by
  unfold omOf
  split
  · exact hx
  · rename_i hfix
    show isNF (.Om x) = true
    simp only [isNF, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hx, by simpa using hfix⟩

/-- `z ≤ Ω_z` -/
theorem le_omOf {z : Tm} (hz : WNF z) : Le z (omOf z) := by
  have h := wnf_omOf hz
  by_cases hf : omegaFixed z = true
  · rw [omOf, ite_eq_left hf]; exact Or.inl rfl
  · rw [omOf, ite_eq_right hf] at h ⊢
    exact Or.inr (lt_om_selfY h)

/-- `e ≤ z` なら `Ω_e ≤ Ω_z`（右辺は項 `omOf z`） -/
theorem om_le_omOf {e z : Tm} (he : WNF (.Om e)) (hz : WNF z) (h : Le e z) :
    Le (.Om e) (omOf z) := by
  by_cases hf : omegaFixed z = true
  · rw [omOf, ite_eq_left hf]
    have hez : Lt e z := by
      rcases h with rfl | h
      · rw [he.om.2] at hf; cases hf
      · exact h
    rcases fixed_shape hz hf with ⟨m, rfl⟩ | hX
    · have hl := lev_le_of_lt_MY hz.M he.om.1 hez
      have hm := hz.M
      exact Or.inr (lt_of_lev_lt' (by simp only [lev]; omega))
    · exact Or.inr ((lt_om_OFG hX hz).mpr hez)
  · rw [omOf, ite_eq_right hf]
    exact le_om_of_leY h

/-- `y < z` なら `Ω_y < Ω_z`（左辺は項 `omOf y`） -/
theorem omOf_lt_om {y z : Tm} (hy : WNF y) (hz : WNF (.Om z)) (h : Lt y z) : Lt (omOf y) (.Om z) := by
  by_cases hf : omegaFixed y = true
  · rw [omOf, ite_eq_left hf]
    exact lt_transY hy hz.om.1 hz h (lt_om_selfY hz)
  · rw [omOf, ite_eq_right hf]
    exact lt_om_iffG.mpr h

/-- `w < z` なら `Ω_w < Ω_z`（右辺は項 `omOf z`） -/
theorem om_lt_omOf {w z : Tm} (hw : WNF (.Om w)) (hz : WNF z) (h : Lt w z) : Lt (.Om w) (omOf z) := by
  have hwF := hw.om.1
  have h1 : Le (succT w) z := succT_leY hwF hz h
  have h2 := om_le_omOf (WNF.om_succT hwF) hz h1
  exact lt_of_lt_of_leY hw (WNF.om_succT hwF) (wnf_omOf hz) (lt_om_iffG.mpr (lt_succT w)) h2

/-- 極限 `η` 未満の `ξ` の後者は `η` 未満 -/
theorem succT_lt_lim {ξ η : Tm} (hξ : WNF ξ) (hη : WNF η) (h : Lt ξ η) (hl : ¬(η = .zero ∨ isSucc η = true)) :
    Lt (succT ξ) η := by
  rcases succT_leY hξ hη h with e | h'
  · exact absurd (Or.inr (e ▸ isSucc_succT ξ)) hl
  · exact h'

end MahloOCF.FS
