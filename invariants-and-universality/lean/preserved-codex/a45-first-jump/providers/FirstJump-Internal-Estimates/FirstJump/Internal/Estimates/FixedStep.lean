import FirstJump.Internal.Estimates.Fixed

/-! Charge and signed comparison of actual finite-depth means on a single
arbitrarily fine grid. No assumption concerning a cross-grid limit. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}

namespace Frame

theorem mean_change (h : GridDef H) (g : t.Legal T q) (x : Real M)
    (e : Cost t.level d 1 (width (Coding.Internal.plan H) d) (envelope H d n t.level)) :
    Change T q d 1 (t.mean H n x q (S d)) (t.mean H n x q d) := by
  let b := t.atDepth H d
  let w := width (Coding.Internal.plan H) d
  let m := envelope H d n t.level
  let φ := positive H d n t.level x
  let ψ := negative H d n t.level x
  have f : KernelD φ := postD h _ _ _ _
  have y : KernelD ψ := preD h _ _ _ _
  have z : b.Legal T q := g.block' _
  have a := z.table (envelope_in h d n t.level) e 0
  rw [stretch_zero] at a
  refine ⟨b.toTable 0 w m,a,b.history universeSet 0 φ,b.history universeSet 0 ψ,
    z.histD (univR _) f _,z.histD (univR _) y _,⟨?_,?_⟩,?_,?_⟩
  · exact fun i j _ _ => z.credit (univR _) f y (f:=m) (fun r s l =>
      ll (RR.Internal.Rounding.to_distance _ _) (monoR _ (envelope_point h d n t.level l x r s))) 0 i j
  · intro i j _ _
    apply z.credit (univR _) y f (f:=m) _ 0 i j
    intro r s l
    refine ll (RR.Internal.Rounding.to_distance _ _) (monoR _ ?_)
    rw [RR.Internal.Rounding.distance_symm]
    exact envelope_point h _ _ _ _ x r s
  · change Close _ ((t.atDepth H d).score universeSet q 0 w (positive H d n t.level x)) _
    unfold w
    rw [post_score h]
    exact ⟨Dyad.add_right _ _,Dyad.add_right _ _⟩
  have v := pre_score h g d n x
  exact ⟨Dyad.le_le v.1 (Dyad.add_right _ _),Dyad.le_le v.2 (Dyad.add_right _ _)⟩

theorem mean_initial (h : GridDef H) (g : t.Legal T q) (x : Real M)
    (e : Cost t.level n (states H d) 0 (startRow H d n t.level)) :
    Initial T q n (states H d) (t.mean H n x q d) := by
  let b := t.atDepth H d
  let φ := first H d n t.level x
  let m := startRow H d n t.level
  have f : KernelD φ := firstD h _ _ _ _
  have z : b.Legal T q := g.block' _
  have a := z.table (start_in h d n t.level) e 0
  rw [stretch_zero] at a
  refine ⟨b.toTable 0 0 m,a,b.history universeSet 0 φ,z.histD (univR _) f _,
    fun i j _ _ => z.initial (univR _) f (f:=m)
      (fun r s l => start_point h d n t.level l x r s) 0 i j,?_⟩
  have y : b.score universeSet q 0 0 φ = t.mean H n x q d := by
    unfold score
    rw [comm 0,p0]
    rfl
  change Close _ (b.score universeSet q 0 0 φ) _
  rw [y]
  exact ⟨Dyad.add_right _ _,Dyad.add_right _ _⟩

theorem cellD {I J K : Γ → N M} (h : GridDef H) (g : t.Legal T q)
    (x : Real M) (n : N M) (d : Num A K) (i : Num A I) (j : Num A J) :
    Num A (fun z => t.cellSum H n x (K z) (I z) (J z)) := by
  simp only [cell_eq]
  let p := ((FnV.fixed (clock h).inside).call d).lo
  let r := pointD t.cr i
  let w := g.code.defn (g.decode.measured r) j
  apply Num.cond (g.decode.region r) _ (Num.const _)
  let L := fun z => pos (Coding.Internal.plan H) (K z)
  apply sigmaD (F:=fun z l => column H (K z) n t.level
    (t.addr (t.v (point t.cr (I z))) (J z)) x (point t.cr (I z)) (point (fair (L z)) l))
    (powerD p)
  let v := IU8114.sampleD ((wordsD p.up).look (Num.norm (V.last A)))
  exact (h (Num.const n) (vdD (FnV.fixed (clock h).inside) d.up (RV.const _) (r.up.join v))
    (Num.const _)).call w.up

theorem mean_internal (h : GridDef H) (g : t.Legal T q) (n : N M) (x : Real M) :
    InternalSeq (t.mean H n x q) := by
  intro Γ A K d
  let p := ((FnV.fixed (clock h).inside).call d).lo
  let j := (Num.norm (V.last A)).up
  let i := Num.norm (V.last A.up)
  have o : Num A.up.up (fun z => select t.cr t.cu q
      (t.cellSum H n x (K z.1.1)) (asN M z.2) (asN M z.1.2)) :=
    Num.cond (q.hitD (pointD t.cr i) (pointD t.cu j))
      (cellD h g x n d.up.up i j) (Num.const 0)
  have u := sigmaD (A:=A.up) (F:=fun z i =>
    select t.cr t.cu q (t.cellSum H n x (K z.1)) i (asN M z.2)) (Num.const t.R) o
  have w := sigmaD (A:=A) (F:=fun z j => sigma t.R (fun i =>
    select t.cr t.cu q (t.cellSum H n x (K z)) i j)) (Num.const t.U) u
  exact ⟨stretchD w (Num.const q.k),(Num.const t.cr.width).add
    ((Num.const t.cu.width).add ((Num.const t.level).add p))⟩

end Frame
end FirstJump.Internal.Estimates
