import Mahlo.FS.NotNF
import Mahlo.FS.SeqSEq

/-! 単純化した定義（`SeqS.lean`）の最終結果。

単純化した基本列 `S.fund`・共終数 `S.dom` は、全ての項で元の定義と一致する（`fund_eqS`・`dom_eqS`、
`SeqSEq.lean`）。これにより、元の定義について示した結果がそのまま単純化した定義の結果になる：

* 標準形の型 `NF` 上で、単純化した定義は基本列の公理を満たす（`fsS : FS NF`、`fund` と `dom` は
  `S.fund`・`S.dom` そのもの）。
* 単純化した定義の基本列で始点 `Ψ_{Ω_0}(M_{n+1})` から到達できる標準形（`IsOTS`）は、可算な標準形
  （`Ω_0` 未満）全体と一致する（`isOTS_iff`・`NOTS_eq`・`countable_iff_reachS`）。 -/

/-- 基本列と共終数を、それぞれ等しい関数に取り替える -/
@[reducible] def FS.ofEq {A : Type} [DecidableEq A] [LT A] [DecidableLT A] [Well_Order A] (F : FS A)
    (f : A → A → A) (d : A → Cof A) (hf : f = F.fund) (hd : d = F.dom) : FS A where
  fund := f
  dom := d
  Z := F.Z
  ofNat := F.ofNat
  ofNat_zero := F.ofNat_zero
  ofNat_dom := by subst hd; exact F.ofNat_dom
  ofNat_fund := by subst hf; exact F.ofNat_fund
  zero_dom := by subst hd; exact F.zero_dom
  zero_unique := by subst hd; exact F.zero_unique
  zero_fund := by subst hf; exact F.zero_fund
  zero_least := F.zero_least
  succ_md := by subst hf hd; exact F.succ_md
  succ_cof := by subst hf hd; exact F.succ_cof
  omega_lt := by subst hf hd; exact F.omega_lt
  omega_mono := by subst hf hd; exact F.omega_mono
  omega_bachmann := by subst hf hd; exact F.omega_bachmann
  omega_cof := by subst hf hd; exact F.omega_cof
  big_lt := by subst hf hd; exact F.big_lt
  big_mono := by subst hf hd; exact F.big_mono
  big_cof := by subst hf hd; exact F.big_cof
  big_regular := by subst hd; exact F.big_regular
  big_dom_le := by subst hd; exact F.big_dom_le
  big_le_fund := by subst hf hd; exact F.big_le_fund
  big_cont := by subst hf hd; exact F.big_cont

namespace MahloOCF.FS.S

open MahloOCF.FS

/-! ### 標準形の上の基本列の公理 -/

/-- 単純化した基本列（`NF` 上） -/
def fundNFS (a ξ : NF) : NF :=
  ⟨S.fund a.1 ξ.1, by rw [fund_eqS]; exact (fundNF props_all a ξ).2⟩

/-- 単純化した共終数（`NF` 上） -/
def domNFS (a : NF) : Cof NF :=
  liftCof (S.dom a.1) (fun σ hd => wnf_dom_big props_all a.2 (by rwa [dom_eqS] at hd))

theorem fundNFS_eq : fundNFS = fundNF props_all :=
  funext fun a => funext fun ξ => Subtype.ext (fund_eqS a.1 ξ.1)

theorem liftCof_congr {c c' : Cof Tm} (e : c = c') (h : ∀ σ, c = .big σ → WNF σ)
    (h' : ∀ σ, c' = .big σ → WNF σ) : liftCof c h = liftCof c' h' := by
  subst e; rfl

theorem domNFS_eq : domNFS = domNF props_all :=
  funext fun a => liftCof_congr (dom_eqS a.1) _ _

/-- **単純化した定義は、標準形の型 `NF` の上で基本列の公理を満たす**（`fund = fundNFS`、`dom = domNFS`） -/
@[reducible] def fsS : _root_.FS NF := FS.ofEq fsNF fundNFS domNFS fundNFS_eq domNFS_eq

theorem fsS_fund : _root_.FS.fund (self := fsS) = fundNFS := rfl
theorem fsS_dom : _root_.FS.dom (self := fsS) = domNFS := rfl

/-! ### 順序数項と可算な標準形 -/

/-- 単純化した定義の順序数項：始点 `notBase n` から単純化した基本列 `t ↦ t[n]` の反復で得られる標準形 -/
inductive IsOTS : NF → Prop
  | base (n : Nat) : IsOTS (baseNF n)
  | step (s : NF) : IsOTS s → ∀ n : Nat, IsOTS (fundNFS s (ofNatNF n))

theorem isOTS_iff_isOT (t : NF) : IsOTS t ↔ IsOT t := by
  constructor
  · intro h
    induction h with
    | base n => exact .base n
    | step s _ n ih => rw [fundNFS_eq]; exact .step s ih n
  · intro h
    induction h with
    | base n => exact .base n
    | step s _ n ih => rw [← fundNFS_eq]; exact .step s ih n

/-- **単純化した定義の順序数項は、可算な標準形全体と一致する**：`IsOTS t ⟺ t < Ω_0` -/
theorem isOTS_iff (t : NF) : IsOTS t ↔ Lt t.1 (.Om .zero) := (isOTS_iff_isOT t).trans (isOT_iff t)

/-- 単純化した定義の順序数項の全体 -/
def NOTS := { s : NF // IsOTS s }

/-- 単純化した定義の順序数項の全体は、可算な標準形全体 `{t : NF // t < Ω_0}` に等しい -/
theorem NOTS_eq : NOTS = { t : NF // Lt t.1 (.Om .zero) } :=
  congrArg Subtype (funext fun t => propext (isOTS_iff t))

/-- 単純化した基本列の一歩 -/
def FundStepS (a b : NF) : Prop := b.1 ≠ .zero ∧ ∃ n : Nat, a = fundNFS b (ofNatNF n)

theorem FundStepS_eq : FundStepS = FundStep := by
  funext a b; unfold FundStepS FundStep; rw [fundNFS_eq]

/-- **可算な標準形全体は、始点 `Ψ_{Ω_0}(M_{n+1})` から単純化した基本列の一歩の推移閉包で到達できる元の全体** -/
theorem countable_iff_reachS (t : NF) :
    Lt t.1 (.Om .zero) ↔ ∃ n : Nat, Relation.TransGen FundStepS t (baseNF n) := by
  rw [FundStepS_eq]; exact countable_iff_reach t

theorem countable_eq_reachS :
    (fun t : NF => Lt t.1 (.Om .zero)) = fun t => ∃ n : Nat, Relation.TransGen FundStepS t (baseNF n) :=
  funext fun t => propext (countable_iff_reachS t)

end MahloOCF.FS.S

/-! `#print axioms` の出力を固定する検査。 -/

/-- info: 'MahloOCF.FS.fund_eqS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.fund_eqS

/-- info: 'MahloOCF.FS.dom_eqS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.dom_eqS

/-- info: 'MahloOCF.FS.S.fsS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.S.fsS

/-- info: 'MahloOCF.FS.S.isOTS_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.S.isOTS_iff

/-- info: 'MahloOCF.FS.S.NOTS_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.S.NOTS_eq

/-- info: 'MahloOCF.FS.S.countable_eq_reachS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.S.countable_eq_reachS
