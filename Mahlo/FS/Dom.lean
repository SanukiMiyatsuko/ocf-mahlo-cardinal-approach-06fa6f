import Mahlo.FS.Seq
import Mahlo.FS.Arith

/-! 列 `info` の基本性質、共終数の分類（後者・0）と、FS の 0・後者・自然数の公理。 -/

namespace MahloOCF.FS

open Tm

/-! ### 列 `info` の基本性質 -/

/-- 共終数が正則項の場合の基本列 -/
def fundBig (t ξ : Tm) : Tm := (info t).1.big ξ

/-- 共終数が `ω` の場合の基本列 -/
def fundNat (t : Tm) (n : Nat) : Tm := (info t).1.nat n

/-- 崩壊先 `π` の族の閉包 -/
def famOf (π : Tm) : Option (Tm → Option Tm → Sq) := match π with | Xi _ _ => (info π).1.fam | _ => none

/-- 崩壊 `Ψ_π(X)` の列 -/
def cs (π X : Tm) : Sq := cseq π (famOf π) X (info X).2

theorem info_psi (π X : Tm) : (info (Psi π X)).1 = cs π X := by cases π <;> rfl

theorem famOf_xi (m : Nat) (q : Tm) : famOf (Xi m q) = some (mahloVK m q (info q).2) := rfl

theorem dom_zero : dom zero = .zero := rfl
theorem dom_M (m : Nat) : dom (M m) = .big (M m) := rfl
theorem dom_plus (a b : Tm) : dom (plus a b) = dom b := rfl
theorem dom_xi (m : Nat) (q : Tm) : dom (Xi m q) = .big (Xi m q) := rfl

/-- `Ω_c` は `c = 0` か後者なら正則、そうでなければ `c` と同じ共終数 -/
def omReg (c : Tm) : Prop := c = zero ∨ isSucc c = true

instance (c : Tm) : Decidable (omReg c) := inferInstanceAs (Decidable (c = zero ∨ isSucc c = true))

/-- `Ω_c`（`c` 極限）の列の項：添字 `ξ` が 0 か後者なら `Ω_{y+1}`、極限なら `Ω_y`（`y` が `Ω` の不動点なら `y`） -/
def omIdx (ξ y : Tm) : Tm := if ξ = zero ∨ isSucc ξ = true then Om (sc y) else omOf y

theorem dom_om (c : Tm) : dom (Om c) = if omReg c then .big (Om c) else dom c := by
  simp only [dom, info, omReg]; split <;> rename_i h <;> simp [h, regS]

theorem dom_psi (π X : Tm) : dom (Psi π X) = (cs π X).dom := by unfold dom; rw [info_psi]

theorem fundBig_plus (a b ξ : Tm) : fundBig (plus a b) ξ = oadd a (fundBig b ξ) := rfl
theorem fundBig_M (m : Nat) (ξ : Tm) : fundBig (M m) ξ = oadd (base (M m)) ξ := rfl
theorem fundBig_xi (m : Nat) (q ξ : Tm) : fundBig (Xi m q) ξ = oadd (base (Xi m q)) ξ := rfl

theorem fundBig_om (c ξ : Tm) :
    fundBig (Om c) ξ = if omReg c then oadd (base (Om c)) ξ else omIdx ξ (fundBig c ξ) := by
  simp only [fundBig, info, omReg, omIdx]; split <;> rename_i h <;> simp [h, regS]

theorem isLimIdx_iff (ξ : Tm) : isLimIdx ξ = true ↔ ¬(ξ = .zero ∨ isSucc ξ = true) := by
  simp [isLimIdx]

theorem isLimIdx_zero : isLimIdx .zero = false := by simp [isLimIdx]

theorem limX_of_not_lim {ξ : Tm} (h : isLimIdx ξ = false) (X : Tm) : limX ξ X = X := by
  cases X <;> simp [limX, h]

theorem limX_zero (X : Tm) : limX .zero X = X := limX_of_not_lim isLimIdx_zero X

theorem limX_xi_lim {ξ : Tm} (h : isLimIdx ξ = true) (m : Nat) (A : Tm) :
    limX ξ (.Xi m A) = base (.Xi m A) := by simp [limX, h]

theorem limX_xi_not_lim {ξ : Tm} (h : isLimIdx ξ = false) (m : Nat) (A : Tm) :
    limX ξ (.Xi m A) = .Xi m A := by simp [limX, h]

theorem limX_psi (ξ π A : Tm) : limX ξ (.Psi π A) = .Psi π A := rfl

theorem fundBig_psi (π X ξ : Tm) : fundBig (Psi π X) ξ = (cs π X).big ξ := by unfold fundBig; rw [info_psi]

theorem fundNat_plus (a b : Tm) (n : Nat) : fundNat (plus a b) n = oadd a (fundNat b n) := rfl

theorem fundNat_om {c : Tm} (hc : ¬ omReg c) (n : Nat) :
    fundNat (Om c) n = Om (sc (fundNat c n)) := by
  unfold omReg at hc; simp only [fundNat, info, if_neg hc]

theorem fundNat_psi (π X : Tm) (n : Nat) : fundNat (Psi π X) n = (cs π X).nat n := by
  unfold fundNat; rw [info_psi]

theorem fund_eq (t ξ : Tm) : fund t ξ =
    match dom t with
    | .zero => zero
    | .one => pred t
    | .omega => fundNat t (natOf ξ)
    | .big σ => fundBig t (if ltB ξ σ then ξ else zero) := rfl

theorem fund_zero_omega {t : Tm} (h : dom t = .omega) : fund t .zero = fundNat t 0 := by
  rw [fund_eq, h]
  rfl

theorem fund_zero_big {t σ : Tm} (h : dom t = .big σ) : fund t .zero = fundBig t .zero := by
  rw [fund_eq, h]
  show fundBig t (if ltB zero σ = true then zero else zero) = _
  split <;> rfl

/-- 加数の列は各加数の列 -/
def Coh (l : DL) : Prop := ∀ p ∈ l, p.2 = (info p.1).1

theorem info_sums_fst : ∀ t : Tm, (info t).2.map Prod.fst = summands t
  | .plus a b => by
    show a :: (info b).2.map Prod.fst = a :: summands b
    rw [info_sums_fst b]
  | .zero | .M _ | .Om _ | .Xi _ _ => rfl
  | .Psi π X => by cases π <;> rfl

theorem coh_sums : ∀ t : Tm, Coh (info t).2
  | .plus a b => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact coh_sums b p hp
  | .zero => by intro p hp; cases hp
  | .M _ | .Om _ | .Xi _ _ => by
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    rfl
  | .Psi π X => by
    intro p hp
    cases π <;> (rcases List.mem_singleton.mp hp with rfl; rfl)

theorem preT_info (X : Tm) : preT (info X).2 = (summands X).dropLast := by
  rw [preT, List.map_dropLast, info_sums_fst]

theorem lastT_info (X : Tm) : lastT (info X).2 = (summands X).getLast?.getD zero := by
  rw [lastT, ← List.getLast?_map, info_sums_fst]

theorem lastS_coh {l : DL} (h : Coh l) : lastS l = (info (lastT l)).1 := by
  unfold lastS lastT
  cases e : l.getLast? with
  | none => rfl
  | some p => exact h p (List.mem_of_getLast? e)

/-! ### 後者 -/

theorem isSucc_principal {x : Tm} (hx : isPrincipal x = true) : isSucc x = (x == one) := by
  simp only [isSucc, summands_principal hx, List.getLast?_singleton, Option.some_beq_some]

theorem isSucc_plus {a b : Tm} (hb : b ≠ zero) : isSucc (plus a b) = isSucc b := by
  obtain ⟨h', t', e⟩ := List.exists_cons_of_ne_nil (summands_ne_nil hb)
  simp only [isSucc, summands_plus, e, List.getLast?_cons_cons]

theorem summands_eq_dropLast_one {a : Tm} (hs : isSucc a = true) :
    summands a = (summands a).dropLast ++ [one] := by
  have h : (summands a).getLast? = some one := by simpa [isSucc] using hs
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp h
  rw [hys, List.dropLast_concat]

theorem wnf_pred {a : Tm} (ha : WNF a) : WNF (pred a) := by
  unfold pred
  apply wnf_ofSummands
  have e : (summands a).dropLast ++ (summands a).drop ((summands a).length - 1) = summands a := by
    rw [List.dropLast_eq_take, List.take_append_drop]
  have h := nfl_summands ha
  rw [← e] at h
  exact nfl_append_left h

/-- 後者 `a` は `pred a + 1` -/
theorem succT_pred {a : Tm} (ha : WNF a) (hs : isSucc a = true) : succT (pred a) = a := by
  have e := summands_eq_dropLast_one hs
  have hp := nfl_principal (nfl_summands ha)
  have h1 : summands (succT (pred a)) = summands a := by
    rw [summands_succT, pred, summands_ofSummands _ (fun x hx => hp x (List.dropLast_subset _ hx))]
    exact e.symm
  calc succT (pred a) = ofSummands (summands (succT (pred a))) :=
        (ofSummands_summands _ (succT_WNF (wnf_pred ha))).symm
    _ = ofSummands (summands a) := by rw [h1]
    _ = a := ofSummands_summands a ha

theorem pred_lt {a : Tm} (ha : WNF a) (hs : isSucc a = true) : Lt (pred a) a := by
  have := lt_succT (pred a)
  rwa [succT_pred ha hs] at this

theorem le_pred {a x : Tm} (ha : WNF a) (hs : isSucc a = true) (hx : WNF x) (h : Lt x a) :
    Le x (pred a) := by
  have hpF := wnf_pred ha
  rcases triY hx hpF with h1 | h1 | h1
  · exact Or.inr h1
  · exact Or.inl h1
  · exfalso
    have h2 : Le (succT (pred a)) x := succT_leY hpF hx h1
    rw [succT_pred ha hs] at h2
    exact not_lt_of_leY ha hx h2 h

end MahloOCF.FS

/-! ### 共終数が 0・後者になる項 -/

namespace MahloOCF.FS

open Tm

theorem app_dom (τ : Tm) (g : Option Nat) (pre : List Tm) (R : Tm) (r : Sq) (e : Tm) (s : Option Sq) :
    (app τ g pre R r e s).dom ≠ .one ∧ (app τ g pre R r e s).dom ≠ .zero := by
  unfold app
  cases s with
  | some s => dsimp only; split <;> simp
  | none => dsimp only; split <;> (try split) <;> simp

theorem mahloVK_dom (m : Nat) (q : Tm) (qs : DL) (τ : Tm) (P : Option Tm) :
    (mahloVK m q qs τ P).dom ≠ .one ∧ (mahloVK m q qs τ P).dom ≠ .zero := by
  unfold mahloVK
  dsimp only
  repeat' split
  all_goals first | exact app_dom _ _ _ _ _ _ _ | simp [towerS]

/-- 標準形の `Ψ_π(X)` では、目標の引数 `r` は `X` 未満 -/
theorem lt_argR {π X r : Tm} (hP : PsiNF π X) (hr : argR? π = some r) : Lt r X := by
  cases π with
  | Xi m q =>
    simp only [argR?, Option.some.injEq] at hr; subst hr
    exact hP.act m q rfl
  | _ => simp [argR?] at hr

theorem wnf_argR {π r : Tm} (hπ : WNF π) (hr : argR? π = some r) : WNF r := by
  cases π with
  | Xi m q => simp only [argR?, Option.some.injEq] at hr; subst hr; exact hπ.xi.2.1
  | _ => simp [argR?] at hr

/-- 標準形の `Ψ_π(X)`（`X` は 0 でない）では、`X` の最後の加数は `r` の対応する残りより大きい -/
theorem lt_tailRaw {π X rt : Tm} (hX : WNF X) (hX0 : X ≠ zero) (hP : PsiNF π X)
    (h : tailRaw (argR? π) (summands X).dropLast = some rt) :
    Lt rt ((summands X).getLast?.getD zero) := by
  cases hr : argR? π with
  | none => rw [hr] at h; simp [tailRaw] at h
  | some r =>
    rw [hr] at h
    have hrX := lt_argR hP hr
    have hrW := wnf_argR hP.piF hr
    simp only [tailRaw] at h
    split at h
    · rename_i hpre
      simp only [Option.some.injEq] at h
      subst h
      have hne := summands_ne_nil hX0
      have eX : summands X = (summands X).dropLast ++ [(summands X).getLast hne] :=
        (List.dropLast_concat_getLast hne).symm
      have eL : (summands X).getLast?.getD zero = (summands X).getLast hne := by
        rw [List.getLast?_eq_some_getLast hne]; rfl
      rw [eL]
      have er : summands r = (summands X).dropLast ++ (summands r).drop (summands X).dropLast.length := by
        have := (List.take_append_drop (summands X).dropLast.length (summands r)).symm
        rw [hpre.2] at this
        exact this
      have hRmem : (summands X).getLast hne ∈ summands X := List.getLast_mem hne
      have hRp := nfl_principal (nfl_summands hX) _ hRmem
      have hDp : ∀ x, x ∈ (summands r).drop (summands X).dropLast.length → isPrincipal x = true :=
        fun x hx => nfl_principal (nfl_summands hrW) x (List.mem_of_mem_drop hx)
      show cmp _ _ = .lt
      rw [cmp_eq, summands_ofSummands _ hDp, summands_principal hRp]
      calc cmpList (List.drop (summands X).dropLast.length (summands r)) [(summands X).getLast hne]
          = cmpList ((summands X).dropLast ++ List.drop (summands X).dropLast.length (summands r))
              ((summands X).dropLast ++ [(summands X).getLast hne]) := (cmpList_append_same _ _ _).symm
        _ = cmpList (summands r) (summands X) := by rw [← er, ← eX]
        _ = .lt := by have := hrX; unfold Lt at this; rw [cmp_eq] at this; exact this
    · cases h

theorem wnf_tailRaw {r rt : Tm} {pre : List Tm} (hr : WNF r) (h : tailRaw (some r) pre = some rt) :
    WNF rt := by
  simp only [tailRaw] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    apply wnf_ofSummands
    have e := (List.take_append_drop pre.length (summands r)).symm
    have hn := nfl_summands hr
    rw [e] at hn
    exact nfl_append_right hn
  · cases h

/-- 崩壊 `Ψ_π(X)` の列の形（`X` が 0 でも後者でもない場合）：引数の下限で塞がるか、最後の加数の近似 -/
theorem cs_lim {π X : Tm} (hX0 : X ≠ zero) (hd : (lastS (info X).2).dom ≠ .one) :
    cs π X = noneS ∨ ∃ s, cs π X = app π none (preT (info X).2) (lastT (info X).2) (lastS (info X).2)
      (adjOf π (preT (info X).2)) s := by
  unfold cs cseq
  dsimp only
  rw [if_neg hX0]
  split
  · exact absurd ‹_› hd
  · exact absurd ‹_› hd
  · split
    · exact Or.inl rfl
    · refine Or.inr ?_
      split
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- 崩壊 `Ψ_π(X)` の列（`X` が後者） -/
theorem cs_succ {π X : Tm} (hX0 : X ≠ zero) (hd : (lastS (info X).2).dom = .one) :
    cs π X = match π with
      | Xi m q => mahloVK m q (info q).2 π
          (if validR π (pred X) then some (Psi π (pred X)) else maxL (frB π π))
      | _ => if validR π (pred X) then mulS (Psi π (pred X)) else noneS := by
  unfold cs cseq
  dsimp only
  rw [if_neg hX0, hd]
  cases π <;> simp [famOf_xi, famSeq]

theorem cs_zero (π : Tm) : cs π zero = match π with
    | Om c => if c = zero then { dom := .one } else mulS (omOf (pred c))
    | _ => noneS := by
  unfold cs cseq; rfl

/-- 崩壊の列の共終数が後者になるのは `Ψ_{Ω_0}(0) = 1` だけ -/
theorem dom_one_iff_psi {π X : Tm} : (cs π X).dom = .one ↔ π = Om zero ∧ X = zero := by
  constructor
  · intro h
    by_cases hX0 : X = zero
    · subst hX0
      rw [cs_zero] at h
      split at h
      · split at h
        · rename_i hc; exact ⟨by rw [hc], rfl⟩
        · simp [mulS] at h
      · simp [noneS] at h
    · by_cases hd : (lastS (info X).2).dom = .one
      · rw [cs_succ hX0 hd] at h
        split at h
        · exact absurd h (mahloVK_dom _ _ _ _ _).1
        · split at h <;> simp [mulS, noneS] at h
      · rcases cs_lim (π := π) hX0 hd with e | ⟨s, e⟩ <;> rw [e] at h
        · simp [noneS] at h
        · exact absurd h (app_dom _ _ _ _ _ _ _).1
  · rintro ⟨rfl, rfl⟩
    rfl

/-- 標準形の `Ψ_π(X)`（`X` が 0 でも後者でもない）の列は引数の下限で塞がらない -/
theorem not_blocked {π X : Tm} (hP : PsiNF π X) (hX0 : X ≠ zero) :
    (tailRaw (argR? π) (preT (info X).2)).any (leB (lastT (info X).2)) = false := by
  rw [preT_info, lastT_info]
  cases e : tailRaw (argR? π) (summands X).dropLast with
  | none => rfl
  | some rt =>
    have hlt := lt_tailRaw hP.aF hX0 hP e
    have hne := summands_ne_nil hX0
    have hRW : WNF ((summands X).getLast?.getD zero) := by
      rw [List.getLast?_eq_some_getLast hne]
      exact ((nfl_summands hP.aF).1 _ (List.getLast_mem hne)).1
    have hrtW : WNF rt := by
      cases hr : argR? π with
      | none => rw [hr] at e; simp [tailRaw] at e
      | some r => rw [hr] at e; exact wnf_tailRaw (wnf_argR hP.piF hr) e
    simp only [Option.any_some]
    cases e' : leB ((summands X).getLast?.getD zero) rt with
    | false => rfl
    | true =>
      exfalso
      have : cmp ((summands X).getLast?.getD zero) rt ≠ .gt := by simpa [leB] using e'
      exact not_lt_of_leY hRW hrtW (le_of_ne_gtY hRW hrtW this) hlt

/-- 標準形の `Ψ_π(X)`（`X` が 0 でも後者でもない）の列は最後の加数の近似 -/
theorem cs_app {π X : Tm} (hP : PsiNF π X) (hX0 : X ≠ zero) (hd : (lastS (info X).2).dom ≠ .one) :
    ∃ s, cs π X = app π none (preT (info X).2) (lastT (info X).2) (lastS (info X).2)
      (adjOf π (preT (info X).2)) s := by
  have hb := not_blocked hP hX0
  unfold cs cseq
  dsimp only
  rw [if_neg hX0]
  split
  · exact absurd ‹_› hd
  · exact absurd ‹_› hd
  · rw [if_neg (by rw [hb]; simp)]
    split
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- 標準形の崩壊 `Ψ_π(X)` の列の共終数は 0 でない -/
theorem cs_dom_ne_zero {π X : Tm} (h : WNF (Psi π X)) : (cs π X).dom ≠ .zero := by
  have hP := h.psi
  by_cases hX0 : X = zero
  · subst hX0
    rw [cs_zero]
    rcases hP.tgt with rfl | ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩
    · simp
    · simp only
      split <;> simp [mulS]
    · exact absurd (hP.act n q rfl) (not_lt_zero q)
  · by_cases hd : (lastS (info X).2).dom = .one
    · rw [cs_succ hX0 hd]
      split
      · exact (mahloVK_dom _ _ _ _ _).2
      · rename_i hxi
        rw [if_pos]
        · simp [mulS]
        · rcases hP.tgt with rfl | ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩
          · simp [validR, argR?]
          · simp [validR, argR?]
          · exact absurd rfl (hxi n q)
    · obtain ⟨s, e⟩ := cs_app hP hX0 hd
      rw [e]; exact (app_dom _ _ _ _ _ _ _).2

/-- 標準形の項の共終数が後者 ⟺ 最後の加数が `1` -/
theorem dom_eq_one_iff : ∀ {t : Tm}, WNF t → (dom t = .one ↔ isSucc t = true)
  | .zero, _ => by simp [dom_zero, isSucc, summands]
  | .M n, _ => by simp [dom_M, isSucc, summands, one]
  | .plus a b, h => by
    obtain ⟨-, hb, -, hb0⟩ := h.plus
    rw [isSucc_plus hb0, ← dom_eq_one_iff hb, dom_plus]
  | .Om c, h => by
    have hc := h.om.1
    rw [dom_om]
    split
    · simp [isSucc, summands, one]
    · rename_i hcs
      rw [dom_eq_one_iff hc]
      constructor
      · intro h'; exact absurd (Or.inr h') hcs
      · intro h'; simp [isSucc, summands, one] at h'
  | .Xi n a, _ => by simp [dom_xi, isSucc, summands, one]
  | .Psi π X, _ => by
    rw [dom_psi, dom_one_iff_psi, isSucc_principal rfl]
    simp [one]

/-- 標準形の項の共終数が 0 ⟺ 項が 0 -/
theorem dom_eq_zero_iff : ∀ {t : Tm}, WNF t → (dom t = .zero ↔ t = zero)
  | .zero, _ => by simp [dom_zero]
  | .M n, _ => by simp [dom_M]
  | .plus a b, h => by
    obtain ⟨-, hb, -, hb0⟩ := h.plus
    simp only [dom_plus, reduceCtorEq, iff_false]
    rw [dom_eq_zero_iff hb]
    exact hb0
  | .Om c, h => by
    have hc := h.om.1
    simp only [dom_om, reduceCtorEq, iff_false]
    split
    · simp
    · rename_i hcs
      rw [dom_eq_zero_iff hc]
      intro e; exact hcs (Or.inl e)
  | .Xi n a, _ => by simp [dom_xi]
  | .Psi π X, h => by
    simp only [dom_psi, reduceCtorEq, iff_false]
    exact cs_dom_ne_zero h

theorem fund_of_dom_one {t : Tm} (ξ : Tm) (h : dom t = .one) : fund t ξ = pred t := by
  rw [fund_eq, h]

theorem wnf_ofNatT (n : Nat) : WNF (ofNatT n) := wnf_mulNat WNF.one rfl n

theorem dom_ofNatT (n : Nat) : dom (ofNatT (n + 1)) = .one := by
  rw [dom_eq_one_iff (wnf_ofNatT _)]
  simp only [isSucc, ofNatT, summands_mulNat (x := one) rfl, List.getLast?_replicate]
  simp

theorem fund_ofNatT (n : Nat) (ξ : Tm) : fund (ofNatT (n + 1)) ξ = ofNatT n := by
  rw [fund_of_dom_one ξ (dom_ofNatT n), pred, ofNatT, summands_mulNat rfl, List.dropLast_replicate]
  rfl

end MahloOCF.FS
