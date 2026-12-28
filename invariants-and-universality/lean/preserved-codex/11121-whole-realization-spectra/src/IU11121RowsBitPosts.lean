import IU11121RowsBitFamily
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

variable {test : V.obj → V.obj → Prop}

def Posted (V : ZFCModel.{0}) (test : V.obj → V.obj → Prop) (Q n : V.obj) :=
  ∃ y, V.mem y (V.app Q n) ∧ MatchesStems V test y

def SmallPosts (V : ZFCModel.{0}) (I A Q : V.obj) :=
  (∃ B, V.Map Q V.omega B) ∧ ∀ n, V.mem n V.omega →
    FiniteSet V (V.app Q n) ∧ ∀ y, V.mem y (V.app Q n) → ∃ F, V.sub F I ∧ FiniteSet V F ∧ V.Map y F A

theorem post_bits {Z' : V.obj} (sc : LayerSchedule D₀ book r X A U f) (re : Records D₀ book r X f g)
    (mg : V.Map g V.omega D₀.presentation.carrier)
    (fus : ExactFusion D₀ g s) (dom : ∀ i, Dom V.toSets s i → V.mem i I)
    (mh : V.Map h V.omega Y) (mx : V.Map X V.omega Z')
    (dec : DecidingSets V D₀.presentation.carrier D₀.presentation.edges r h τ X)
    (code : AboveFormula φ) :
    ∃ Q, SmallPosts V I A Q ∧
      ∀ G (gen : Generic D₀.order G), s ∈ G →
        ∀ test, StemRule D₀ book G test → ∀ n, V.mem n V.omega →
          (gen.mem (finalMap gen (V.app h n)) (gen.name τ) ↔ Posted V test Q n) := by
  let σ := push X (push g (push h (push I (push A (push J (push book.conditions
    (push book.edges (push D₀.presentation.edges (push D₀.presentation.carrier (V.env τ))))))))))
  obtain ⟨B,Q,mQ,ev⟩ := witness_function (A:=V.omega) (postSetD V φ) σ (by
    intro n mn
    obtain ⟨F,_,_,_,_,e⟩ := re n mn
    obtain ⟨D,L,Y,d,pat,read,_⟩ := sc.read e
    obtain ⟨S,hS⟩ := V.cut L (push Y (push D₀.presentation.carrier (push D₀.presentation.edges
      (push (V.app h n) (V.env τ)))))
      (fun z => ∃ w, V.atPair (z 1) (z 0) w ∧ BitTrue V (z 2) (z 3) (z 4) (z 5) w)
      (by repeat' first | apply bitTrueD | apply ZFCModel.D.some | apply ZFCModel.D.atPair | apply ZFCModel.D.both)
    have si : V.sub F I := fun i m =>
      dom _ ((fus.domain _).mpr ⟨⟨_,mn⟩,(e.listed.1 _).mp (e.active _ m)⟩)
    exact ⟨S,D,_,_,F,L,Y,d,(mg.2 _ mn).2,(mh.2 _ mn).2,si,e.small,pat,
      (pattern_read_iff book code).mpr read,hS⟩)
  refine ⟨Q,⟨⟨_,mQ⟩,?_⟩,?_⟩
  · intro n mn
    obtain ⟨_,_,_,F,L,_,_,_,_,sub,fin,pat,_,e⟩ := ev n mn
    have ss : V.sub (V.app Q n) L := fun _ m => ((e _).mp m).1
    exact ⟨finite_of_bound (sub_bound ss) pat.1,fun _ m => ⟨F,sub,fin,pat.2.1 _ (ss _ m)⟩⟩
  intro G gen gs test rule n mn
  obtain ⟨D,p,x,F,L,Y,mD,mp,xx,_,_,pat,read,e⟩ := ev n mn
  obtain rfl := map_at mg mp
  obtain rfl := map_at mh xx
  obtain rfl := map_at mx mD
  obtain ⟨t,y,w,gt,my,yw,showY,gw⟩ := ((pattern_read_iff book code).mp read).hit gen
    (gen.weaker _ gs _ (fus.below ⟨n,mn⟩))
  have ok := rule.matching gt showY
  have bit := ((dec n mn w).mp (pair_domain pat.2.2.1 yw).2).2.read
    (P:=D₀.presentation) gen gw (gen.valid _ gw)
  refine ⟨fun m => ⟨y,(e _).mpr ⟨my,w,yw,bit.mpr m⟩,ok⟩,?_⟩
  rintro ⟨a,ma,mat⟩
  obtain ⟨al,v,av,b⟩ := (e _).mp ma
  obtain rfl := rule.det pat my al ok mat
  have eq := (map_at pat.2.2.1 av).symm.trans (map_at pat.2.2.1 yw)
  subst v
  exact bit.mp b

end
end IU11121.Spectra.FreshRows
