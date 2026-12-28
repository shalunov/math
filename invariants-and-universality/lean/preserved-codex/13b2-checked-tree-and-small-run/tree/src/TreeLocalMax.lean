import TreeRegister
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing

theorem shorten (v : V.sub s u) (p : V.sub t s)
    (c : Compare V V.omega (C V) a u J t K) :
    Compare V V.omega (C V) a s K t K := by
  refine ⟨p,refl K,?_⟩
  intro x y
  obtain ⟨_,m,b,w⟩ := c.2.2 _ y
  exact ⟨_,m,b,fun i r h z n e => w i r h z n (Out.mono v e)⟩
variable {forms : List Formula}
namespace ChosenHull
variable (h : ChosenHull W H A U f p F g forms)
include h

theorem obstruct (w : Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) L)
    (m : Maximal V (V.app f W.Q) L B) (k : V.mem a F) (d : Fixed V a B)
    (o : V.mem (V.ordered s J) (V.app f W.Q)) (b : V.sub R a)
    (t₀ : Defeat V V.omega (C V) W.Q a B s J R) : False := by
  have c := h.ready.candidate
  have stock := fun x => c.slice.d.stock (x := x) W c.second
  obtain ⟨y,e,z,u,l,r⟩ := m.2.2 _ o
  obtain ⟨i,I,g₀,rfl⟩ := split_stock W ((stock _).mp u).1
  obtain ⟨t,K,g₁,rfl⟩ := split_stock W ((stock _).mp (m.1 _ e)).1
  have a₀ := (stock_pair W _ _).mp ((stock _).mp o).1
  have j := h.broad w u o l
  have f₀ := h.broad w u (m.1 _ e) r
  have x := (h.master.extendsFilter _ k).2.2
  have v := h.master.master.valid
  apply t₀.2.2.2 _ _ _ e rfl
  rcases common_prefix W a₀ g₁ g₀ j.1 f₀.1 with p|p
  · exact .inr (revert_compare v (down b x) (fun _ w => ⟨_,(t₀.2.1.2 _ w).2⟩)
      (shorten f₀.1 p j))
  exact .inl (revert_compare v x (d _ _ _ e rfl) (shorten j.1 p f₀))

theorem determined (n : V.mem N A) (r : ReadsTable V (V.app f W.Q) (V.app f N) F B)
    (w : Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) L)
    (m : Maximal V (V.app f W.Q) L B) :
    V.mem B A ∧ V.app f B = B ∧ V.mem B U ∧ V.sub B W.Q ∧ Count V B ∧
    ∃ a, V.mem a F ∧ Fixed V a B ∧ ¬ Cross.Failure W a B := by
  obtain ⟨a,D,u,k,d,o,e⟩ := h.registered n
  have j := h.single w m
  obtain rfl := h.readback n r j k d e.1
  obtain ⟨_,v⟩ := StemCode.valid_stems_exist W
  have c := count_single v e.1.1 j
  have z := h.ready.candidate.slice.d
  have eq := z.antichain (W := W) e.1.1 c d
  refine ⟨d,eq,eq ▸ (z.maps.1.2 _ d).1,e.1.1,c,_,k,e.2.1,?_⟩
  rw [failure W]
  rcases e.2.2 with b|⟨_,_,_,rfl,b,t⟩
  · exact b
  exact (h.obstruct w m k e.2.1 o b t).elim
end ChosenHull

end IU13B2.Dyadic.InternalTree
