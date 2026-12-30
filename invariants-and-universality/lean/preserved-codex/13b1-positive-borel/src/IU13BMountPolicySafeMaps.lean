import IU13BMountPolicySafe
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
variable {K₀ O₀ : M.obj}
variable (q : Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g)
include q

theorem Scheme.type_map (zs : M.mem z Z) :
    ∃ typ, M.Map typ I Z ∧ ∀ i, M.mem i I → M.mem (M.ordered M.one i) S →
       M.app g (M.ordered M.one i) = M.ordered M.two (M.app typ i) := by
  obtain ⟨R,r⟩ := M.relate I Z (push M.one (push M.two (push S (M.env g))))
    (fun a => ∀ y, y = M.ordered (a 2) (a 0) → M.mem y (a 4) →
      ∃ v, v = M.ordered (a 3) (a 1) ∧ M.atPair (a 5) y v) (by sets16410)
  obtain ⟨typ,m,t⟩ := select r fun i hi => by
    by_cases safe : M.mem (M.ordered M.one i) S
    · obtain ⟨post,edge⟩ := q.policies.safe_answer safe (q.graph.answer hi).2
      obtain ⟨v,e,kv⟩ := (q.graph.second hi ((q.policies.safe _).mp post).1).mp edge
      obtain ⟨_,_,_,vv,eq⟩ := q.legal.1 _ kv
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      have row := (q.policies.closedMap.2 _
        ((q.policies.closedDomain _).mpr ⟨safe,(q.graph.answer hi).2⟩)).2
      refine ⟨v,vv,?_⟩
      rintro y rfl _
      exact ⟨_,e,row⟩
    refine ⟨z,zs,?_⟩
    rintro y rfl no
    exact (safe no).elim
  refine ⟨typ,m,?_⟩
  intro i hi h
  obtain ⟨_,rfl,eq⟩ := t _ hi _ rfl h
  exact map_at q.policies.closedMap eq

theorem Scheme.raw_map (bx : b.X = M.two) :
    ∃ act, M.Map act Z M.two ∧ ∀ z, M.mem z Z → M.mem (M.ordered M.two z) S →
      ¬M.mem (M.ordered M.two z) T →
      M.mem (M.ordered M.empty (M.app raw (M.ordered z (M.app act z)))) S ∧
      M.app g (M.ordered M.two z) = M.ordered M.empty (M.app raw (M.ordered z (M.app act z))) := by
  obtain ⟨R,r⟩ := M.relate Z M.two
    (push M.two (push M.empty (push S (push T (push g (M.env raw))))))
    (fun a => ∀ y, y = M.ordered (a 2) (a 0) → M.mem y (a 4) → ¬M.mem y (a 5) →
      ∃ i h v, i = M.ordered (a 0) (a 1) ∧ M.atPair (a 7) i h ∧
        v = M.ordered (a 3) h ∧ M.mem v (a 4) ∧ M.atPair (a 6) y v) (by sets16410)
  obtain ⟨act,m,t₀⟩ := select r fun z hz => by
    by_cases h : M.mem (M.ordered M.two z) S ∧ ¬M.mem (M.ordered M.two z) T
    · obtain ⟨x,xb,hs,e⟩ := q.safe_digit hz h.1 h.2
      have row := (q.policies.closedMap.2 _ ((q.policies.closedDomain _).mpr h)).2
      refine ⟨x,bx ▸ xb,?_⟩
      rintro y rfl _ _
      exact ⟨_,_,_,rfl,(q.data.action.2 _ (q.run_digit hz xb).1).2,rfl,hs,e ▸ row⟩
    refine ⟨M.one,at_top _ _,?_⟩
    rintro y rfl ys yt
    exact (h ⟨ys,yt⟩).elim
  refine ⟨act,m,?_⟩
  intro z hz hs ht
  obtain ⟨_,h₀,_,rfl,v,rfl,u,e⟩ := t₀ _ hz _ rfl hs ht
  change M.atPair raw (M.ordered z (M.app act z)) h₀ at v
  rw [map_at q.data.action v]
  exact ⟨u,map_at q.policies.closedMap e⟩

end Policies
end Arena
end IU13B1.Neeman
