import IU11122SectionBarrier

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G₀ : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen
variable {τ : V.obj}

/-- Actual preservation of positivity of the rational-open length
outer measure for every checked old set of signed cuts. -/
theorem length_outer_preservation {S' c' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rc : Rays V S c)
    (law : SignedRayLaw V S c η) (sub : V.sub Z S) (big : ¬LebesgueLengthNull V Z)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rc' : Rays 𝓔 S' c') (gp : p ∈ G₀) :
    ¬LebesgueLengthNull 𝓔 (ι Z) := by
  intro loss
  have pos := (signed_length_positive_iff hs rc law sub).mp big
  obtain ⟨J',H',fresh⟩ := open_book rc'
  obtain ⟨R',sp⟩ := recipe_space 𝓔 J'
  obtain ⟨D',h',tight⟩ :=
    tight_recipes fresh sp (checked_line_subset fair P gen hs sub hs') loss
  obtain ⟨J,H,I,T,q,τ,f,X,U,h,L,t,s,y,δ,r,ν,g,W,a,book,rq,_,_,_,_,len,fin,
    _,_,_,_,fac,safe,B,_,_,_,_,_,_,pb,_,hb,_,_⟩ :=
    uniform_named_sections fair P gen hs rc law sub pos hs' rc' gp fresh tight
  refine section_barrier rc book rq law.1 fac.prob fac.alg fac.tags fac.sections
    fac.positive pb (fun z mz => ((hb z).mp mz).2) ?_
  intro v mv l hl
  obtain ⟨_,_,_,u,run,_,_,sm,read⟩ := safe_section hs rc law book len rq fin (safe v mv) hl
  exact ⟨u,run.measured,sm,read⟩

theorem closed_length_agreement {Ξ : V.obj} {Y δ f' : (𝓔).obj}
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rc : Rays V S c)
    (law : SignedRayLaw V S c η) (agree : LengthAgreement V S)
    (mz : V.Map z k S) (iz : V.InjOn z k)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S c Ξ)
    (range : ∀ i, V.mem i k → V.mem (V.app z i) Ξ)
    (hy : ∀ y, (𝓔).mem y Y ↔ SignedCut 𝓔 y) (ry : Rays 𝓔 Y δ)
    (mf : (𝓔).Map f' Y Y) :
    ∃ Z g' T a w, V.sub Z S ∧ ¬ LebesgueLengthNull V Z ∧ (𝓔).sub (ι Z) Y ∧
      ¬ LebesgueLengthNull 𝓔 (ι Z) ∧ Meas (𝓔).toSets Y δ Y δ g' ∧
      (∀ y, (𝓔).mem y (ι Z) → (𝓔).app g' y = (𝓔).app f' y) ∧
      (𝓔).mem T δ ∧ OpenOnLine 𝓔 Y w ∧ Diff (𝓔).toSets Y w T ∧
      LineContinuousOn 𝓔 Y g' T ∧ (∃ n : N 𝓔, ∀ y, (𝓔).mem y T → SignedBox 𝓔 n y) ∧
      Intersection (𝓔).toSets (ι Z) T a ∧ ¬ LebesgueLengthNull 𝓔 a ∧
      ∀ y, (𝓔).mem y a → (𝓔).app g' y = (𝓔).app f' y := by
  obtain ⟨τ,p,eq,gp,hp,tot⟩ := full_graph_condition P gen hy mf
  obtain ⟨Z,sub,big,_,read⟩ :=
    length_name_readback fair P hp tot hs rc law agree mz iz zs null range
  obtain ⟨g',mg,sub',hit⟩ := read gen gp Y δ hy ry
  rw [eq] at hit
  have good := length_outer_preservation fair P gen hs rc law sub big hy ry gp
  obtain ⟨η',law'⟩ := signed_ray_probability hy ry
  have keep := (signed_length_positive_iff hy ry law' sub').mp good
  obtain ⟨m,_,w,T,a,_,op,_,mt,dif,cont,box,cap,_,positive⟩ :=
    signed_bounded_lusin hy ry law' mg sub' keep
  exact ⟨Z,g',T,a,w,sub,big,sub',good,mg,hit,mt,op,dif,cont,⟨m+m,box⟩,cap,positive,
    fun _ ma => hit _ ((cap _).mp ma).1⟩

end
end IU11122
