import Mahlo.FS.Def
import Mahlo.FS.Class

/-! 基本列の定義（`Seq.lean` を単純化したもの）。`Seq.lean` と同じ列を返す（`fssimp` で標本を検査）。

列は記述の木を作ってから解釈するのでなく、共終数と項の関数の組 `Sq` として直接作る。

* 和 `(a + s)[ξ] = a ⊕ s[ξ]`、正則項 `σ[ξ] = base σ ⊕ ξ`、`Ω_c`（`c` 極限）は `Ω_{c[ξ]+1}`（`ξ` が極限なら
  `Ω_{c[ξ]}`）。
* 崩壊 `Ψ_π(X)`：`X = 0` なら `1` か `Ω_c·(n+2)`。`X = X'+1` なら、`π = Ω_c` で `Ψ_π(X')·(n+2)`、`π = Ξ_m(q)` で
  `π` の族の閉包 `mahloVK`。極限 `X = pre + R` なら近似 `Ψ_π(pre ⊕ (c ⊕ R[ν]))`（`app`）。
* 近似 `app`：`R` の共終数が `π` 以上の正則項 `σ` なら、添字の列で対角化する（`diag`）。 -/

namespace MahloOCF.FS.S

open Tm
open MahloOCF.FS (ltB leB nsum oadd mulNat natOf pred sc base argR? validR frB maxL maxO maxOpt tailRaw
  tower virtK)

/-- 列：共終数、正則型の項 `big ξ`、`ω` 型の項 `nat n`。共終数が `Ξ_m(q)` の列は、その族の閉包の列を
    上限 `τ` と種 `P` から作る関数 `fam` を持つ -/
structure Sq where
  dom : Cof Tm
  big : Tm → Tm := fun _ => zero
  nat : Nat → Tm := fun _ => zero
  fam : Option (Tm → Option Tm → Sq) := none

def Sq.first (s : Sq) : Tm := match s.dom with | .big _ => s.big zero | _ => s.nat 0

def noneS : Sq := { dom := .zero }
def towerS (G : Tm) : Sq := { dom := .omega, nat := fun n => tower G (n + 1) }
def mulS (B : Tm) : Sq := { dom := .omega, nat := fun n => mulNat B (n + 2) }

/-- 加数とその列 -/
abbrev DL := List (Tm × Sq)

def lastT (l : DL) : Tm := (l.getLast?.map Prod.fst).getD zero
def lastS (l : DL) : Sq := (l.getLast?.map Prod.snd).getD noneS
def preT (l : DL) : List Tm := l.dropLast.map Prod.fst

/-- `p` を満たす加数の最後のもので分ける -/
def splitD (p : Tm → Bool) (ys : DL) : Option (List Tm × Tm × Sq) :=
  let zs := ys.takeWhile (fun s => p s.1)
  zs.getLast?.map (fun (R, r) => (preT zs, R, r))

/-- `x ↦ f k x` を `n` 回 -/
def itr (f : Nat → Tm → Tm) (x : Tm) : Nat → Tm
  | 0 => x
  | k + 1 => f k (itr f x k)

/-- 添字 `ξ` が極限 -/
def isLimIdx (ξ : Tm) : Bool := !(ξ == zero) && !isSucc ξ

/-! ### 前線の中の点の探索 -/

/-- `x` が `e` の中に、`x` 以上の節点だけを通って現れる -/
def selfVis (x : Tm) : Tm → Bool
  | plus a b => selfVis x a || selfVis x b
  | Om a => selfVis x a
  | Xi m a => Xi m a == x || (leB x (Xi m a) && selfVis x a)
  | Psi p a => Psi p a == x || (leB x (Psi p a) && (selfVis x p || selfVis x a))
  | _ => false

/-- `t` の中の `Ψ_σ(·)` で、`ub` 以下で `ub` の中で見えるものの最大のもの -/
def maxColl (σ ub : Tm) : Tm → Option Tm
  | plus a b => maxOpt (maxColl σ ub a) (maxColl σ ub b)
  | Om a | Xi _ a => maxColl σ ub a
  | Psi p a =>
    maxOpt (if p == σ && leB (Psi p a) ub && selfVis (Psi p a) ub then some (Psi p a) else none)
      (maxOpt (maxColl σ ub p) (maxColl σ ub a))
  | _ => none

/-- `M_m` の塔 `γ ↦ Ξ_m(pre ⊕ R[γ])`（`X = pre + R`）の障害の探索（`top` なら `M_m` 未満の節点を分解し、
    そうでなければ `M_m` 未満の前線を探す） -/
def kNd (m : Nat) (X : Tm) (top : Bool) (z : Tm) : Option Tm :=
  let up (u? : Option Tm) (v : Tm) := u?.map (fun u => if ltB u v then u else v)
  match top, z with
  | true, plus a b => maxOpt (kNd m X true a) (kNd m X true b)
  | true, Om e => kNd m X true e
  | true, Psi ρ a => up (kNd m X true ρ) (Psi ρ a)
  | true, Xi j ζ => if j ≠ m then none else if ltB ζ X then up (kNd m X false ζ) (Xi j ζ) else some (Xi j ζ)
  | false, plus a b => maxOpt (kNd m X false a) (kNd m X false b)
  | false, Om e => kNd m X false e
  | false, Xi j a => if ltB (Xi j a) (M m) then kNd m X true (Xi j a) else kNd m X false a
  | false, Psi p a =>
    if ltB (Psi p a) (M m) then kNd m X true (Psi p a) else maxOpt (kNd m X false p) (kNd m X false a)
  | _, _ => none
termination_by 2 * z.size + (if top then 0 else 1)
decreasing_by all_goals (simp only [Tm.size, ↓reduceIte]; omega)

/-- 目標 `τ` の前線から `f` で探した点の最大のもの -/
def frMax (τ : Tm) (f : Tm → Option Tm) : Option Tm := ((frB τ τ).map f).foldr maxOpt none

/-- 目標 `τ` の引数の下限のための調整：下限が `pre ⊕ rt` なら `rt + 1` -/
def adjOf (τ : Tm) (pre : List Tm) : Tm := ((tailRaw (argR? τ) pre).map sc).getD zero

/-! ### 近似と対角化 -/

/-- 近似の引数：`g = none`（`Ψ`）なら `pre ⊕ (e ⊕ x)`、`g = some m`（`Ξ_m`）なら `pre ⊕ (e # x)`
    （`# 0` は加数の並びに直すだけ） -/
def arg (g : Option Nat) (pre : List Tm) (e x : Tm) : Tm :=
  oadd (ofSummands pre) (match g with | none => nsum (oadd e x) zero | some _ => nsum zero (nsum e x))

/-- 近似：`Ψ_τ(arg)` か `Ξ_m(arg)` -/
def ap (τ : Tm) (g : Option Nat) (pre : List Tm) (e x : Tm) : Tm :=
  match g with
  | none => Psi τ (arg g pre e x)
  | some m => Xi m (arg g pre e x)

/-- 対角化での `σ` への崩壊（`k` は段の番号）：`M_m` は `Ξ_m`（`M_m⁺` を越えれば仮想的な崩壊）、他は `Ψ_σ` -/
def col (σ δ : Tm) (k : Nat) : Tm :=
  match σ with
  | M m => if leB δ (succM m) then Xi m δ else virtK m k
  | _ => if validR σ δ then Psi σ δ else base σ

/-- 対角化（`R` の共終数 `σ` が `τ` 以上）の `n` 番目：添字の列 `γ_n` での近似 -/
def diag (τ σ : Tm) (g : Option Nat) (pre : List Tm) (R : Tm) (r : Sq) (e : Tm) (n : Nat) : Tm :=
  let P := ofSummands pre
  let apx γ := ap τ g pre e (r.big γ)
  -- 近似の値そのもので進める（`Ξ` の族では種 `e` が始点）
  let inside := if g.isNone then itr (fun _ => apx) zero (n + 1)
    else itr (fun _ γ => ap τ g pre zero (r.big γ)) e (n + 1)
  match σ, g with
  | M m, none =>
    if leB (succM m) (oadd P R) then apx (itr (fun k γ => col σ (arg none pre e (r.big γ)) k) zero n)
    else
      -- `Ξ_m` の塔：始点は目標の前線の障害の最大のもの（`0` からの塔が 1 段目で越えるなら `0`）
      let s := (frMax τ (kNd m (oadd P R) true)).filter (fun s => !ltB s (Xi m (oadd P (r.big zero))))
      apx (itr (fun k γ => col σ (oadd P (r.big γ)) k) (s.getD zero) n)
  | M _, some _ => inside
  | _, _ =>
    if σ = τ then inside
    else
      -- `σ` への崩壊の塔
      let st γ := oadd P (oadd (adjOf σ pre) (r.big γ))
      apx (itr (fun k γ => col σ (st γ) k) (if validR σ (oadd P (r.big zero)) then zero else col σ (st zero) 0) n)

/-- 近似の列 `g(pre ⊕ (e, R[s(ν)]))`（添字の列 `s` が無ければ `R[ν]`）。`R` の共終数が `τ` 以上の正則項なら
    対角化。`Ξ_m` では添字 `ν` が極限なら始点 `Ψ_{Ξ_m(A)}(A+1)` -/
def app (τ : Tm) (g : Option Nat) (pre : List Tm) (R : Tm) (r : Sq) (e : Tm) (s : Option Sq := none) : Sq :=
  let lim ξ A := match A with | Xi m B => if isLimIdx ξ then base (Xi m B) else A | _ => A
  match s with
  | some s =>
    { dom := match s.dom with | .big σ => .big σ | _ => .omega
      big := fun ξ => lim ξ (ap τ g pre e (r.big (s.big ξ)))
      nat := fun n => ap τ g pre e (r.big (s.nat n))
      fam := s.fam }
  | none =>
    { dom := match r.dom with | .big σ => if ltB σ τ then .big σ else .omega | _ => .omega
      big := fun ξ => lim ξ (ap τ g pre e (r.big ξ))
      nat := fun n => match r.dom with
        | .big σ => if ltB σ τ then zero else diag τ σ g pre R r e n
        | _ => ap τ g pre e (r.nat n)
      fam := r.fam }

/-! ### 崩壊の列 -/

/-- `Ξ_m(ξ)`（`ξ < q`）の閉包（`qs` は `q` の加数、上限 `τ`、種 `P`） -/
def mahloVK (m : Nat) (q : Tm) (qs : DL) (τ : Tm) (P : Option Tm) : Sq :=
  -- 種 `s` が `R` 未満でなければ `s` の上の `Ω` の塔
  let mk (pre : List Tm) (R : Tm) (r : Sq) (s : Tm) :=
    if s ≠ zero ∧ ltB s R = false then towerS s else app τ (some m) pre R r s
  if q = zero then towerS (maxO P (base (M m)))
  else if isSucc q then
    let s := maxO P (Xi m (pred q))
    match splitD (leB τ) qs.dropLast with
    | some (pre, R, r) => mk pre R r s
    | none => towerS s
  else
    let s0 := app τ (some m) (preT qs) (lastT qs) (lastS qs) zero
    match P with
    | none => s0
    | some p =>
      if ltB p s0.first then s0
      else if s0.first = p then app τ (some m) (preT qs) (lastT qs) { lastS qs with nat := fun n => (lastS qs).nat (n + 1) } zero
      else
        match splitD (ltB p) qs with
        | some (pre, R, r) => mk pre R r p
        | none => towerS p

def famSeq (f : Option (Tm → Option Tm → Sq)) (τ : Tm) (P : Option Tm) : Sq := (f.map (· τ P)).getD noneS

/-- 崩壊 `Ψ_π(X)` の列（`pf` は `π` の族、`xs` は `X` の加数） -/
def cseq (π : Tm) (pf : Option (Tm → Option Tm → Sq)) (X : Tm) (xs : DL) : Sq :=
  let pre := preT xs
  let R := lastT xs
  let a (s : Option Sq) := app π none pre R (lastS xs) (adjOf π pre) s
  if X = zero then
    match π with
    | Om c => if c = zero then { dom := .one } else mulS (omOf (pred c))
    | _ => noneS
  else
    match (lastS xs).dom, π with
    | .one, Xi _ _ => famSeq pf π (if validR π (pred X) then some (Psi π (pred X)) else maxL (frB π π))
    | .one, _ => if validR π (pred X) then mulS (Psi π (pred X)) else noneS
    | d, _ =>
      -- 引数の下限で塞がる
      if (tailRaw (argR? π) pre).any (leB R) then noneS
      else match d with
        | .big σ@(Xi _ _) =>
          if !ltB σ π && !decide (σ = π) && ltB (Psi σ (oadd (ofSummands pre) R)) (Psi π (oadd (ofSummands pre) R)) then
            -- 外に足す型：添字は、目標の前線の中の `Ψ_σ(·)` の最大のもの（無ければ始点）の上の `σ` の族の閉包
            let p := maxO (frMax π (fun e => maxColl σ e e)) (base σ)
            a (some (famSeq (lastS xs).fam σ (some p)))
          else a none
        | _ => a none

/-- 正則項 `σ` の列 `σ[ξ] = base σ ⊕ ξ` -/
def regS (σ : Tm) (fam : Option (Tm → Option Tm → Sq) := none) : Sq :=
  { dom := .big σ, big := fun ξ => oadd (base σ) ξ, fam := fam }

/-- 項を下から一度だけたどり、自身の列と加数ごとの列を作る -/
def info : Tm → Sq × DL
  | zero => (noneS, [])
  | M n => (regS (M n), [(M n, regS (M n))])
  | plus a b =>
    let s := (info b).1
    ({ s with big := fun ξ => oadd a (s.big ξ), nat := fun n => oadd a (s.nat n) }, (a, (info a).1) :: (info b).2)
  | Om c =>
    let s := (info c).1
    let t : Sq := if c = zero ∨ isSucc c = true then regS (Om c)
      else { s with big := fun ξ => if ξ = zero ∨ isSucc ξ = true then Om (sc (s.big ξ)) else omOf (s.big ξ),
                    nat := fun n => Om (sc (s.nat n)) }
    (t, [(Om c, t)])
  | Xi m q => let t := regS (Xi m q) (some (mahloVK m q (info q).2)); (t, [(Xi m q, t)])
  | Psi π X =>
    let t := cseq π (match π with | Xi _ _ => (info π).1.fam | _ => none) X (info X).2
    (t, [(Psi π X, t)])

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
