import RelayLevyExtensionNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X D R F : V.obj}

def SeenLegal (V : ZFCModel.{0}) (R F x i : V.obj) : Prop :=
  ∃ a, V.atPair F i a ∧ V.atPair R x a

def LeastLegal (V : ZFCModel.{0}) (R F x i : V.obj) : Prop :=
  SeenLegal V R F x i ∧ ∀ j, V.mem j i → ¬SeenLegal V R F x j

theorem least_legal_move (x : V.obj) (h : ∃ i, V.mem i V.omega ∧ SeenLegal V R F x i) :
    ∃ i, V.mem i V.omega ∧ LeastLegal V R F x i := by
  obtain ⟨I,e⟩ := V.cut V.omega (push R (push F (V.env x)))
    (fun s => SeenLegal V (s 1) (s 2) (s 3) (s 0)) (by unfold SeenLegal; sets16410)
  change ∀ i, V.mem i I ↔ V.mem i V.omega ∧ SeenLegal V R F x i at e
  obtain ⟨i,hi,hl⟩ := h
  have iv := (e _).mpr ⟨hi,hl⟩
  obtain ⟨j,hj,min⟩ := V.laws.foundation I (fun h => V.laws.empty_spec _ (h ▸ iv))
  obtain ⟨jo,jl⟩ := (e _).mp hj
  exact ⟨j,jo,jl,fun k kj w => min k kj ((e _).mpr ⟨V.omega_ord.1 _ jo _ kj,w⟩)⟩

theorem least_legal_unique {x i j : V.obj} (hi : V.mem i V.omega) (hj : V.mem j V.omega)
    (a : LeastLegal V R F x i) (b : LeastLegal V R F x j) : i = j := by
  rcases V.omega_ord.2.2 _ _ hi hj with eq|h|h
  · exact eq
  · exact (b.2 _ h a.1).elim
  · exact (a.2 _ h b.1).elim

/-- Given an in-model enumeration of the genuine move set, make a single
in-model strategy table choosing the first legal move at every designated
position. The least index is computed in the model's own ω. -/
theorem legal_move_table (f : V.Map F V.omega D)
    (onto : ∀ a, V.mem a D → ∃ i, V.mem i V.omega ∧ V.atPair F i a)
    (legal : ∀ x, V.mem x X → ∃ a, V.mem a D ∧ V.atPair R x a) :
    ∃ I L, V.Map I X V.omega ∧ V.Map L X D ∧
    ∀ x, V.mem x X →
      LeastLegal V R F x (V.app I x) ∧
      V.app L x = V.app F (V.app I x) ∧ V.atPair R x (V.app L x) := by
  obtain ⟨I,d⟩ := V.relate X V.omega (push R (V.env F))
    (fun s => LeastLegal V (s 2) (s 3) (s 0) (s 1))
    (by unfold LeastLegal SeenLegal; sets16410)
  change V.Rel X V.omega I (LeastLegal V R F) at d
  obtain ⟨im,il⟩ := d.map (fun x hx => by
    obtain ⟨a,ha,p⟩ := legal x hx
    obtain ⟨i,hi,e⟩ := onto _ ha
    obtain ⟨j,hj,u⟩ := least_legal_move x ⟨i,hi,a,e,p⟩
    exact ⟨j,hj,u,fun k kh h => least_legal_unique kh hj h u⟩)
  obtain ⟨L,l⟩ := V.relate X D (push I (V.env F))
    (fun s => ∃ i, V.atPair (s 2) (s 0) i ∧ V.atPair (s 3) i (s 1)) (by sets16410)
  change V.Rel X D L (fun x a => ∃ i, V.atPair I x i ∧ V.atPair F i a) at l
  obtain ⟨lm,lr⟩ := l.map (fun x hx => by
    have iw := (im.2 _ hx).1
    refine ⟨_,(f.2 _ iw).1,⟨_,(im.2 _ hx).2,(f.2 _ iw).2⟩,?_⟩
    rintro a _ ⟨i,i₀,j⟩
    exact (map_at f j).symm.trans (congrArg (V.app F) (map_at im i₀).symm))
  refine ⟨I,L,im,lm,?_⟩
  intro x hx
  obtain ⟨i,i₀,h⟩ := lr _ hx
  have ef := (map_at f h).symm.trans (congrArg (V.app F) (map_at im i₀).symm)
  obtain ⟨a,k,p⟩ := (il _ hx).1
  exact ⟨il _ hx,ef,by rwa [ef,map_at f k]⟩

end IU13B2.Dyadic.InternalTree.Loom
