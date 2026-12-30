import B2RootedFall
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}

/-- Pull a path back with the identical initial vertex, even when the
    ground omega and the graph are externally ill-founded. -/
theorem rooted_path_down (h : Branch N₀ (ι.j T) (ι.j E) s₀) (p : V.mem a T)
    (r : N₀.app s₀ N₀.empty = ι.j a) :
    ∃ b, Branch V T E b ∧ V.app b V.empty = a := by
  obtain ⟨_,_,_,u,c,ω⟩ := Fragment.universe_above V (V.pair T E)
  have m := u.transitive _ c
  have t := m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have e := m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have w := stage u ω
  obtain ⟨A,R,f,am,_,d⟩ := assembly w t e
  obtain ⟨B,bm,s⟩ := w.diff t am
  have start : V.mem a B := (s _).mpr ⟨p,fun k =>
    rooted_fall d h (r.symm ▸ (ι.mem _ _).mpr k)⟩
  have next (x) (b : V.mem x B) : ∃ y, V.mem y B ∧ V.atPair E x y := by
    obtain ⟨v,l⟩ := (s _).mp b
    by_contra n
    apply d.insert w t e v l
    intro y j k
    exact Classical.byContradiction fun q => n ⟨y,(s _).mpr ⟨j,q⟩,k⟩
  obtain ⟨g,_,q,j⟩ := w.choice bm e next
  obtain ⟨b,l,y⟩ := V.iterate q start
  refine ⟨b,Branch.large (A := B) ⟨l,?_⟩ (fun _ z => ((s _).mp z).1),map_at l y.1⟩
  intro i z
  rw [V.run_eval q l y _ z]
  exact j _ (l.2 _ z).1

end IU13B2.Dyadic.InternalTree.Loom
