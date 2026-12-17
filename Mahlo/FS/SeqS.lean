import Mahlo.FS.Def
import Mahlo.FS.Class

/-! 基本列の定義（`Seq.lean` を単純化したもの）。

`Seq.lean` と同じ列を返す（`fssimp` で標本を検査）。違いは書き方だけ：

* 近似の引数 `combine` は、`Ψ` では有効性の調整 `c`、`Ξ` では種 `P` の一方しか使わない（`Ψ` の近似の種は
  常に `0`、`Ξ` の近似の調整は常に `0`）ので、`app`・`iapp` の 2 つの欄を 1 つの欄 `e` にまとめた。
* `Ψ` の近似の目標は常に値の上限 `τ` と同じなので、`Gen.psi` は目標を持たない。
* 対角化の 4 つの型（`canonK`・`outsideMode`・`seedOut` の組み合わせ）を `Mode` の 4 つの場合にまとめ、
  添字の列 `gam` と近似の引数 `argOf` を場合ごとに 1 行ずつで書いた。
* 到達しない分岐を除いた：`mkApp` の `none`（`Ψ` では引数が標準形なら下限で塞がらない、`Ξ` では種は常に `R`
  未満）、`col` の `base σ`（外に足す型の塔は調整 `c_σ` で常に有効）・正準な塔の `virtK`（近似が `M_m⁺` 未満）、
  `SeqD.nat` の `app` で共終数が `τ` 未満の正則項の場合。
* 族の記述 `Fam` は `Ξ_m(q)` のときしか使わないので `Option`、`reg` の始点は常に `base σ` なので欄を除いた、
  `mul` の係数は常に `2`。
* `outFix` は極限の崩壊の列でしか使わないので `limitSeq` に入れた。証明用の補助 `bigRaw`・`limX`・`closedPt`
  は定義から外した。 -/

namespace MahloOCF.FS.S

open Tm
open MahloOCF.FS (ltB leB nsum oadd mulNat natOf pred sc base argR? validR frB maxL maxO maxOpt tailRaw
  tower virtK)

/-- 近似の生成関数：目標 `τ` への崩壊 `Ψ_τ` か `Ξ_m` -/
inductive Gen where
  | psi
  | xi (m : Nat)

def Gen.ap (τ : Tm) : Gen → Tm → Tm
  | .psi, δ => Psi τ δ
  | .xi m, δ => Xi m δ

/-- 列の記述 -/
inductive SeqD where
  /-- 列なし（`0`） -/
  | none
  /-- 後者 -/
  | one
  /-- 正則項：共終数 `σ`、`[ξ] = base σ ⊕ ξ`。`σ = Ξ_m(q)` なら `qs` は `q` の加数とその列の記述 -/
  | reg (σ : Tm) (qs : List (Tm × SeqD))
  /-- `a + s` -/
  | add (a : Tm) (s : SeqD)
  /-- `Ω_c`（`c` 極限）：`[ξ] = omIdx ξ (c[ξ])` -/
  | om (s : SeqD)
  /-- `[n] = B·(n+2)` -/
  | mul (B : Tm)
  /-- `[n] = Ω` の塔の `n+1` 段目 -/
  | tower (G : Tm)
  /-- 近似 `g(pre ⊕ (e, R[ν]))`。`τ` は値の上限（`Ψ` の目標）、`r` は `R` の列の記述、`e` は `Ψ` なら有効性の
      調整（`pre ⊕ (e ⊕ R[ν])`）、`Ξ` なら種（`pre ⊕ (e # R[ν])`） -/
  | app (τ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (e : Tm)
  /-- 列を一つずらす（`[n] = s[n+1]`） -/
  | shift (s : SeqD)
  /-- 添字の列 `s` による近似 `g(pre ⊕ (e, R[s[ν]]))` -/
  | iapp (τ : Tm) (g : Gen) (pre : List Tm) (r : SeqD) (e : Tm) (s : SeqD)
  deriving Inhabited

abbrev DL := List (Tm × SeqD)

def lastT (l : DL) : Tm := (l.getLast?.map Prod.fst).getD zero
def lastS (l : DL) : SeqD := (l.getLast?.map Prod.snd).getD .none
def preT (l : DL) : List Tm := l.dropLast.map Prod.fst

/-- `p` を満たす加数の最後のもので分ける -/
def splitD (p : Tm → Bool) (ys : DL) : Option (List Tm × Tm × SeqD) :=
  let zs := ys.takeWhile (fun s => p s.1)
  zs.getLast?.map (fun (R, r) => (preT zs, R, r))

/-- 近似の引数 -/
def arg (g : Gen) (pre : List Tm) (e x : Tm) : Tm :=
  match g with
  | .psi => oadd (ofSummands pre) (oadd e x)
  | .xi _ => oadd (ofSummands pre) (nsum e x)

/-- 添字 `ξ` が極限（`0` でも後者でもない） -/
def isLimIdx (ξ : Tm) : Bool := !(ξ == zero) && !isSucc ξ

/-- `Ω_c`（`c` 極限）の添字 `ξ` の項（`y = c[ξ]`）：`ξ` が極限なら `Ω_y`（不動点なら `y`）、それ以外は `Ω_{y+1}` -/
def omIdx (ξ y : Tm) : Tm := if isLimIdx ξ then omOf y else Om (sc y)

/-- 近似の値：`Ξ_m(A)` は添字 `ξ` が極限なら始点 `Ψ_{Ξ_m(A)}(A+1)` -/
def limAp (τ : Tm) (g : Gen) (ξ A : Tm) : Tm :=
  match g with
  | .xi m => if isLimIdx ξ then base (Xi m A) else Xi m A
  | .psi => Psi τ A

def SeqD.dom : SeqD → Cof Tm
  | .none => .zero
  | .one => .one
  | .reg σ _ => .big σ
  | .add _ s | .om s | .shift s => s.dom
  | .app τ _ _ _ r _ =>
    match r.dom with
    | .big σ => if ltB σ τ then .big σ else .omega
    | _ => .omega
  | .iapp _ _ _ _ _ s =>
    match s.dom with
    | .big σ => .big σ
    | _ => .omega
  | .mul _ | .tower _ => .omega

def SeqD.big : SeqD → Tm → Tm
  | .reg σ _, ξ => oadd (base σ) ξ
  | .add a s, ξ => oadd a (s.big ξ)
  | .om s, ξ => omIdx ξ (s.big ξ)
  | .shift s, ξ => s.big ξ
  | .app τ g pre _ r e, ξ => limAp τ g ξ (arg g pre e (r.big ξ))
  | .iapp τ g pre r e s, ξ => limAp τ g ξ (arg g pre e (r.big (s.big ξ)))
  | _, _ => zero

/-! ### 対角化（`R` の共終数 `σ` が値の上限 `τ` 以上） -/

/-- 対角化の型：`M_m` への正準な塔（近似が `M_m⁺` 未満）・`M_m` への仮想的な塔・`σ` への崩壊の塔
    （外に足す型）・近似の値そのもので進める（`σ = τ`、または `Ξ` の族の `M_m` への対角化） -/
inductive Mode where
  | canon (m : Nat)
  | outM (m : Nat)
  | outS
  | inside

def mode (τ σ : Tm) (g : Gen) (pre : List Tm) (R : Tm) : Mode :=
  match σ, g with
  | M m, .psi => if leB (succM m) (oadd (ofSummands pre) R) then .outM m else .canon m
  | M _, .xi _ => .inside
  | _, _ => if σ = τ then .inside else .outS

/-! ### 前線の中の点の探索 -/

/-- `x` が `e` の中に、`x` 以上の節点だけを通って現れる -/
def selfVis (x : Tm) : Tm → Bool
  | plus a b => selfVis x a || selfVis x b
  | Om a => selfVis x a
  | Xi m a => Xi m a == x || (leB x (Xi m a) && selfVis x a)
  | Psi p a => Psi p a == x || (leB x (Psi p a) && (selfVis x p || selfVis x a))
  | _ => false

/-- `t` の中の、`σ` への崩壊 `Ψ_σ(·)` で値が `ub` 以下のもののうち、`ub` の中で見えるものの最大のもの -/
def maxColl (σ ub : Tm) : Tm → Option Tm
  | plus a b => maxOpt (maxColl σ ub a) (maxColl σ ub b)
  | Om a | Xi _ a => maxColl σ ub a
  | Psi p a =>
    maxOpt (if p == σ && leB (Psi p a) ub && selfVis (Psi p a) ub then some (Psi p a) else none)
      (maxOpt (maxColl σ ub p) (maxColl σ ub a))
  | _ => none

/-- 塔 `γ_{k+1} = Ξ_m(pre ⊕ R[γ_k])`（`X = pre + R`）の障害の探索。`top` なら節点 `z` は `M_m` 未満で、塔の
    閉包の分解（和・`Ω`・崩壊先・`Ξ_m(ζ)`（`ζ < X`）の引数の `M_m` についての前線）でたどり、分解できない
    節点（`Ξ_m(ζ)`（`ζ ≥ X`））と、分解の先に自身以上の障害を持つ節点のうち最大のものを返す（`z` の中に、
    それ以上の節点だけを通って見える）。`top` でなければ `Ξ_m(ζ)` の引数 `ζ` の中で `M_m` 未満の前線を探す -/
def kNd (m : Nat) (X : Tm) (top : Bool) (z : Tm) : Option Tm :=
  match top, z with
  | true, plus a b => maxOpt (kNd m X true a) (kNd m X true b)
  | true, Om e => kNd m X true e
  | true, Psi ρ a =>
    match kNd m X true ρ with
    | none => none
    | some u => some (if ltB u (Psi ρ a) then u else Psi ρ a)
  | true, Xi j ζ =>
    if j = m then
      if ltB ζ X then
        match kNd m X false ζ with
        | none => none
        | some u => some (if ltB u (Xi j ζ) then u else Xi j ζ)
      else some (Xi j ζ)
    else none
  | true, _ => none
  | false, plus a b => maxOpt (kNd m X false a) (kNd m X false b)
  | false, Om e => kNd m X false e
  | false, Xi j a => if ltB (Xi j a) (M m) then kNd m X true (Xi j a) else kNd m X false a
  | false, Psi p a =>
    if ltB (Psi p a) (M m) then kNd m X true (Psi p a)
    else maxOpt (kNd m X false p) (kNd m X false a)
  | false, _ => none
termination_by 2 * z.size + (if top then 0 else 1)
decreasing_by all_goals (simp only [Tm.size, ↓reduceIte]; omega)

/-- 目標 `τ` の前線の、塔（`X = pre + R`）の障害の最大のもの -/
def kNeed (m : Nat) (τ X : Tm) : Option Tm :=
  ((frB τ τ).map (kNd m X true)).foldr maxOpt none

/-- 目標 `τ` の引数の下限のための調整：下限が `pre ⊕ rt` なら `rt + 1` -/
def adjOf (τ : Tm) (pre : List Tm) : Tm := ((tailRaw (argR? τ) pre).map sc).getD zero

/-- `M_m` の正準な塔の始点：目標の前線の障害の最大のもの `s`（`0` から始めた塔が 1 段目で越えるなら `0`） -/
def kTop (τ : Tm) (m : Nat) (pre : List Tm) (R : Tm) (r : SeqD) : Tm :=
  match kNeed m τ (oadd (ofSummands pre) R) with
  | none => zero
  | some s => if ltB s (Xi m (oadd (ofSummands pre) (r.big zero))) then zero else s

/-- 対角化の添字の列 `γ_k` -/
def gam (τ σ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (e : Tm) : Nat → Tm
  | 0 =>
    match mode τ σ g pre R with
    | .canon m => kTop τ m pre R r
    | .outM _ => zero
    | .outS =>
      if validR σ (oadd (ofSummands pre) (r.big zero)) then zero
      else Psi σ (oadd (ofSummands pre) (oadd (adjOf σ pre) (r.big zero)))
    | .inside => match g with | .psi => zero | .xi _ => e
  | k + 1 =>
    let γ := gam τ σ g pre R r e k
    match mode τ σ g pre R with
    | .canon m => Xi m (oadd (ofSummands pre) (r.big γ))
    | .outM m =>
      let δ := arg g pre e (r.big γ)
      if leB δ (succM m) then Xi m δ else virtK m k
    | .outS => Psi σ (oadd (ofSummands pre) (oadd (adjOf σ pre) (r.big γ)))
    | .inside => g.ap τ (arg g pre (match g with | .psi => e | .xi _ => zero) (r.big γ))

def SeqD.nat : SeqD → Nat → Tm
  | .shift s, n => s.nat (n + 1)
  | .add a s, n => oadd a (s.nat n)
  | .om s, n => Om (sc (s.nat n))
  | .mul B, n => mulNat B (n + 2)
  | .tower G, n => FS.tower G (n + 1)
  | .app τ g pre R r e, n =>
    match r.dom with
    | .big σ =>
      let e' := match mode τ σ g pre R, g with | .inside, .xi _ => zero | _, _ => e
      g.ap τ (arg g pre e' (r.big (gam τ σ g pre R r e n)))
    | _ => g.ap τ (arg g pre e (r.nat n))
  | .iapp τ g pre r e s, n => g.ap τ (arg g pre e (r.big (s.nat n)))
  | _, _ => zero

def SeqD.first (s : SeqD) : Tm :=
  match s.dom with
  | .big _ => s.big zero
  | _ => s.nat 0

/-! ### 崩壊の列の記述 -/

/-- `Ξ_m(ξ)`（`ξ < q`）の閉包（`qs` は `q` の加数、種 `P`、値は `τ` 未満） -/
def mahloVK (m : Nat) (q : Tm) (qs : DL) (τ : Tm) (P : Option Tm) : SeqD :=
  if q = zero then .tower (maxO P (base (M m)))
  else if isSucc q then
    let s := maxO P (Xi m (pred q))
    match splitD (leB τ) qs.dropLast with
    | some (pre, R, r) => .app τ (.xi m) pre R r s
    | none => .tower s
  else
    let s0 : SeqD := .app τ (.xi m) (preT qs) (lastT qs) (lastS qs) zero
    match P with
    | none => s0
    | some p =>
      if ltB p s0.first then s0
      else if s0.first = p then .app τ (.xi m) (preT qs) (lastT qs) (.shift (lastS qs)) zero
      else
        match splitD (ltB p) qs with
        | some (pre, R, r) => .app τ (.xi m) pre R r p
        | none => .tower p

/-- 目標の族（`Ξ_m(q)`）の、種 `P` より上の閉包 -/
def famSeq (fam : Option (Nat × Tm × DL)) (τ : Tm) (P : Option Tm) : SeqD :=
  match fam with
  | some (m, q, qs) => mahloVK m q qs τ P
  | none => .none

/-- 共終数 `Ξ_m(q)` の族：`q` の加数とその列の記述 -/
def SeqD.famOf : SeqD → Option (Nat × Tm × DL)
  | .reg (Xi m q) qs => some (m, q, qs)
  | .add _ s | .om s | .shift s => s.famOf
  | .app _ _ _ _ r _ => r.famOf
  | .iapp _ _ _ _ _ s => s.famOf
  | _ => Option.none

/-- 外に足す型で族の閉包を添字にする場合の種 -/
def a2Seed (σ τ : Tm) : Tm :=
  maxO (((frB τ τ).map (fun e => maxColl σ e e)).foldr maxOpt none) (base σ)

/-- 極限 `X`（加数 `xs`）の崩壊 `Ψ_τ(X)` の列：最後の加数 `R` の近似。`R` の共終数 `σ = Ξ_k(e)` が `τ` より
    大きく `Ψ_σ(X) < Ψ_τ(X)` なら、添字は `σ` の族の閉包 -/
def limitSeq (τ X : Tm) (xs : DL) : SeqD :=
  let pre := preT xs
  let r := lastS xs
  let c := adjOf τ pre
  match r.dom with
  | .big σ@(Xi _ _) =>
    if ltB τ σ && ltB (Psi σ X) (Psi τ X) then
      .iapp τ .psi pre r c (famSeq r.famOf σ (some (a2Seed σ τ)))
    else .app τ .psi pre (lastT xs) r c
  | _ => .app τ .psi pre (lastT xs) r c

/-- 崩壊 `Ψ_π(X)` の列 -/
def cseq (π : Tm) (fam : Option (Nat × Tm × DL)) (X : Tm) (xs : DL) : SeqD :=
  if X = zero then
    match π with
    | Om c => if c = zero then .one else .mul (omOf (pred c))
    | _ => .none
  else
    match (lastS xs).dom, π with
    | .one, Xi _ _ =>
      famSeq fam π (if validR π (pred X) then some (Psi π (pred X)) else maxL (frB π π))
    | .one, _ => .mul (Psi π (pred X))
    | _, _ => limitSeq π X xs

/-! ### 項の解析 -/

/-- 項を下から一度だけたどり、自身の列の記述と加数ごとの記述を作る -/
def info : Tm → SeqD × DL
  | zero => (.none, [])
  | M n => let s := .reg (M n) []; (s, [(M n, s)])
  | plus a b => let ib := info b; (.add a ib.1, (a, (info a).1) :: ib.2)
  | Om c =>
    let s := if c = zero ∨ isSucc c = true then .reg (Om c) [] else .om (info c).1
    (s, [(Om c, s)])
  | Xi m q => let s := .reg (Xi m q) (info q).2; (s, [(Xi m q, s)])
  | Psi π X => let s := cseq π (info π).1.famOf X (info X).2; (s, [(Psi π X, s)])

def dom (t : Tm) : Cof Tm := (info t).1.dom

def fund (t ξ : Tm) : Tm :=
  let s := (info t).1
  match s.dom with
  | .zero => zero
  | .one => pred t
  | .omega => s.nat (natOf ξ)
  | .big σ => s.big (if ltB ξ σ then ξ else zero)

/-- info: 'MahloOCF.FS.S.fund' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fund

end MahloOCF.FS.S
