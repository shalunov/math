import IU11122ClosedLineExtension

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

/-- The preservation implication with explicit full signed lines in V
and in its actual generic extension. No ground mass or extension mass
is an input. The embedding maps into the universally null set itself. -/
theorem length_agreement_preservation {Ξ : V.obj} {Y : (𝓔).obj}
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rc : Rays V S c)
    (agree : LengthAgreement V S)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S c Ξ)
    (mz : V.Map z k Ξ) (iz : V.InjOn z k)
    (hy : ∀ y, (𝓔).mem y Y ↔ SignedCut 𝓔 y) : LengthAgreement 𝓔 Y := by
  have label : V.Map z k S :=
    ⟨mz.1,fun i mi => ⟨zs _ (mz.2 _ mi).1,(mz.2 _ mi).2⟩⟩
  obtain ⟨η,law⟩ := signed_ray_probability hs rc
  obtain ⟨δ,ry⟩ := signed_borel 𝓔 Y
  obtain ⟨η',law'⟩ := signed_ray_probability hy ry
  intro f' mf
  obtain ⟨Z,g',T,a,w,_,_,_,_,_,_,_,op,dif,cont,_,cap,positive,hit⟩ :=
    closed_length_agreement fair P gen hs rc law agree label iz zs null
      (fun _ mi => (mz.2 _ mi).1) hy ry mf
  have st : (𝓔).sub a T := fun _ m => ((cap _).mp m).2
  have sy := cut_chain st cont.2.1
  have pos := (signed_length_positive_iff hy ry law' sy).mp positive
  have ne : a ≠ (𝓔).empty := by
    intro eq
    exact pos ⟨_,empty_measurable_line law'.1.1,law'.1.2.2.2.1,by rw [eq]; exact fun _ m => m⟩
  obtain ⟨y,my⟩ := inhabited_of_ne (V:=𝓔) ne
  obtain ⟨g,cg,read⟩ := closed_line_extension hy op dif cont (st y my)
  exact ⟨g,a,cg,sy,positive,fun _ m => (read _ (st _ m)).trans (hit _ m)⟩

end
end IU11122
