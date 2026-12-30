import B2SpansFromColumns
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

theorem risingTuple.image (ι : Inclusion V N₀) (r : risingTuple V m X z) :
    risingTuple N₀ (ι.j m) (ι.j X) (ι.j z) := by
  obtain ⟨a,p⟩ := check_block ι r.1
  refine ⟨a,?_⟩
  intro i j u v w
  obtain ⟨i,x,rfl⟩ := (ι.members _ _).mp u
  obtain ⟨j,y,rfl⟩ := (ι.members _ _).mp v
  rw [p _ x,p _ y]
  exact (ι.mem _ _).mpr (r.2 _ _ x y ((ι.mem _ _).mp w))

theorem risingTuple.reflect (ι : Inclusion V N₀) {a : N₀.obj} (mw : V.mem m V.omega)
    (r : risingTuple N₀ (ι.j m) (ι.j X) a) : ∃ z, risingTuple V m X z ∧ ι.j z = a := by
  obtain ⟨z,zm,rfl⟩ := rank_old_map ι mw r.1
  have p := (check_block ι zm).2
  refine ⟨z,⟨zm,?_⟩,rfl⟩
  intro i j u v w
  have t := r.2 _ _ ((ι.mem _ _).mpr u) ((ι.mem _ _).mpr v) ((ι.mem _ _).mpr w)
  rw [p _ u,p _ v] at t
  exact (ι.mem _ _).mp t

theorem graphSpan.graph_data (h : graphSpan V B i κ χ d)
    (mw : V.mem m V.omega) (l : risingTuple V m χ z) :
    sharpLiteralConstructible V B z :=
  sharp_marked_internal_finite_maps V B κ m mw z (l.widen h.strip).1
    (fun _ _ b => sharp_literal_constructible_all_ordinals V B
      (ord_mem h.cap (h.strip _ (pair_domain l.1 b).2)))

theorem graphSpan.packet_move (h : graphSpan V B i κ χ d) (mw : V.mem m V.omega)
    (l : risingTuple V m χ z) (q : risingTuple V m χ t₀) (a : V.mem α i) (b : V.mem β i) :
    ordMove V B α β (graphSeed V B i κ z t₀) :=
  ⟨h.agree _ mw _ _ l q,.inl ⟨rfl,.inl rfl⟩,.inl ⟨rfl,.inr (.inl a)⟩,
    .inl ⟨rfl,.inr (.inl b)⟩,fun _ w => .inl ⟨rfl,.inr (.inl (h.anchor.1 _ a _ w))⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
