import B2ShortRows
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
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}

structure shortModel (G : SharpEMDecoder V) (B γ X H j U L T Q : V.obj) : Prop where
  cut : relativeLast V (sharpMarkedDefBase V (V.adjoin B γ)) j U
  trans : V.isTrans T
  bound : V.mem (V.succ γ) T
  mark : V.mem (V.adjoin B γ) T
  table : sharpEMBoundedModel G U (V.adjoin B γ) L (V.succ γ) X H T Q
  canonical : sharpEMCanonicalModel G j U (V.adjoin B γ) L (V.succ γ) X H T Q

theorem shortPlace.canonical (h : internalBlock V B γ J f) (b : V.sub B γ)
    (p : shortPlace V X J i j H) (G : SharpEMDecoder V) :
    ∃ U L T Q, shortModel G B γ X H j U L T Q := by
  have o := (h.2.1 _ p.top).1
  have gs := h.clear p.top
  have r : V.sub (V.adjoin B γ) (V.succ γ) := fun k y =>
    (V.mem_succ _ _).mpr (((V.adjoin_iff _ _ _).mp y).imp (b _) id)
  obtain ⟨U,u⟩ := sharp_marked_stage_exists V (V.adjoin B γ) j o
  obtain ⟨L,l,m⟩ := sharp_actual_em_canonical_at o u
  obtain ⟨t,y,s⟩ := h.frame p.top b u
  have a : V.Map H X U :=
    ⟨p.map.1,fun _ v => ⟨s _ (p.inside _ v).2,(p.map.2 _ v).2⟩⟩
  obtain ⟨T,Q,z,w,g,q⟩ := sharp_actual_em_bounded_model G t m (ord_mem o gs) r (s _ gs) y a
    (fun _ v => (h.2.1 _ (p.map.2 _ v).1).1) (fun _ v => h.clear (p.map.2 _ v).1)
    (fun _ _ x y => (p.order _ _ x y).mpr)
  exact ⟨_,_,_,_,u,z,w,g,q,sharp_actual_em_canonical_model o gs r u l m q⟩

theorem shortModel.reads {G : SharpEMDecoder V} (r : shortModel G B γ X H j U L T Q)
    (fr : sharpEMCutFrame V (V.adjoin B γ) j U L K E D) :
    K = G.C ∧ ∃ Fixed Key Words Z α Stock, V.sub Z U ∧
      SharpEMMount V X H (V.succ γ) (V.adjoin B γ) Fixed Key Words Z α Stock ∧
      V.Rel K Words Q (fun c w => V.atPair D c (V.app α w)) := by
  obtain ⟨_,Fixed,Key,Words,Z,α,Stock,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    m,q,th,_⟩ := r.canonical
  obtain ⟨e,s⟩ := sharp_actual_em_frame_reader fr.2 q.old
  have sub := q.hull
  have zu : V.sub Z U := by
    intro x a
    exact sub.inside _ (sub.seed _ a)
  refine ⟨e,Fixed,Key,Words,Z,α,Stock,zu,m,?_⟩
  subst K
  refine ⟨th.1,?_⟩
  intro c w b wc
  have y := m.full (V.app α w) |>.mpr ⟨w,wc,rfl⟩
  exact (th.2 _ _ b wc).trans (s _ _ b ⟨y.1,fun _ v => ⟨zu _ (y.2 _ v).1,(y.2 _ v).2⟩⟩).symm

end IU13B2.Dyadic.InternalTree.Loom
