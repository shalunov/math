import TreeLimit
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

theorem initial (h : Search V S a f B₀ T E) (g : Branch V T E b) :
    ∃ s m n w u v, At V b s m n w u v := by
  obtain ⟨e,p⟩ := g.1.2 _ V.laws.infinity.1.1
  obtain ⟨_,_,_,_,_,_,r,_⟩ := (h.nodes _).mp e
  exact ⟨_,_,_,_,_,_,_,_,p,r⟩

theorem ambient (h : Search V S a f B₀ T E) (valid : StemCode.ValidStems W S)
    (v : Valid V a) (sub : V.sub B₀ W.Q) (idx : Index V a f) :
    Cross.Failure W a B₀ ↔ ∃ b, Branch V T E b := by
  refine ⟨forward h valid v idx,?_⟩
  rintro ⟨b,g⟩
  obtain ⟨s,m,_,_,_,_,r⟩ := initial h g
  obtain ⟨o,k⟩ := (valid _).mp (frame h g r).stem
  obtain ⟨_,x⟩ := read_thread V false b s m
  obtain ⟨_,y⟩ := read_thread V true b s m
  exact (panels W).mpr ⟨_,_,_,_,o,k,limit_panel h g r x y valid sub idx⟩

theorem tree (W : Stock V) (v : Valid V a) (sub : V.sub B₀ W.Q) :
    ∃ S f T E j Z c, StemCode.ValidStems W S ∧ Index V a f ∧
      Search V S a f B₀ T E ∧ Count V T ∧ Count V E ∧ Numbering V T E j Z c ∧
      (Cross.Failure W a B₀ ↔ ∃ b, Branch V T E b) ∧
      (¬ Cross.Failure W a B₀ ↔ ∃ R g, Rank V T E R g) := by
  obtain ⟨S,s⟩ := StemCode.valid_stems_exist W
  obtain ⟨f,i⟩ := indices v
  obtain ⟨T,E,h,b,c⟩ := search a f B₀ s
  obtain ⟨_,_,_,n⟩ := number E b
  have e := ambient h s v sub i
  exact ⟨_,_,_,_,_,_,_,s,i,h,b,c,n,e,(not_congr e).trans (ranking V T E)⟩

end IU13B2.Dyadic.InternalTree
