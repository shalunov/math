import B2GraphSpans
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E C : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection

theorem graphSpan.make (t : sharpEMTailTest V B 𝓙) (h : 𝓙 i)
    (ow : V.mem V.omega i) (o : V.Ordinal d) :
    ∃ κ χ, graphSpan V B i κ χ d := by
  obtain ⟨n,on,dn,wn⟩ := graphSpan.joint_length o
  have gd := sharp_actual_em_tail_sound t
  have oi := gd.ord i h
  obtain ⟨f,Y,m,b,u⟩ := t.2.1 _ _ (ordinal_succ_native on) oi
  have ns := (V.mem_succ n n).mpr (.inr rfl)
  have sub : V.sub n (V.succ n) := fun _ v => (V.mem_succ _ _).mpr (.inl v)
  obtain ⟨g,a,e⟩ := restrict_map m sub
  obtain ⟨χ,_,a',sur⟩ := coloredRange a
  have r j (hj : V.mem j n) : V.app g j = V.app f j := (map_at m (e _ (a.2 _ hj).2)).symm
  have l : risingTuple V n χ g := by
    refine ⟨a',?_⟩
    intro j k p q t'
    rw [r _ p,r _ q]
    exact u _ _ (sub _ p) (sub _ q) t'
  have incl : V.sub χ (V.app f n) := by
    intro x v
    obtain ⟨j,p,rfl⟩ := sur _ v
    rw [r _ p]
    exact u _ _ (sub _ p) ns p
  obtain ⟨w,y⟩ := l.restrict_length wn
  have strip : silverStrip V 𝓙 i (V.app f n) χ := by
    refine ⟨h,(b _ ns).1,(b _ ns).2,⟨incl,w,y⟩,?_⟩
    intro x v
    obtain ⟨j,p,rfl⟩ := sur _ v
    rw [r _ p]
    exact b _ (sub _ p)
  obtain ⟨_,_,_,_,_,_,fr⟩ := silverFrame.make t strip
  refine ⟨_,χ,oi,ow,gd.ord _ strip.cap,strip.above,incl,l.restrict_length dn,?_⟩
  intro m mw z t' q p
  exact graphSeed.agree fr (fr.fullType mw q p) ow mw (q.widen incl) (p.widen incl)

theorem internalColumns.spans (h : internalColumns V) : graphSpans V := by
  intro B γ o a d k r l
  obtain ⟨J,t⟩ := h B γ o a
  obtain ⟨i,b,w,c⟩ := silverJoint t V.omega_ord l
  obtain ⟨κ,χ,z⟩ := graphSpan.make t b w r
  exact ⟨i,κ,χ,c,z⟩

theorem silver_spans (h : silverHolds V (silverEvery sharpEMTheta)) : graphSpans V := by
  apply internalColumns.spans
  intro B γ o a
  obtain ⟨w,_,t⟩ := silverTail h o a
  exact ⟨_,t⟩

end IU13B2.Dyadic.InternalTree.Loom
