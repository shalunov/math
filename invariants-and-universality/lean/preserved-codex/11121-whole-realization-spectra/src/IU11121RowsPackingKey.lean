import IU11121RowsInputPack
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

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

def PackingKey (V : ZFCModel.{0}) (f : V.obj) :=
  ∃ K U A B, V.Product V.omega V.omega K ∧ V.sub K U ∧ V.sub V.omega U ∧
    V.Product V.two U A ∧ V.Product V.two A B ∧ V.Map f B V.omega ∧ V.InjOn f B

theorem packing_key (V : ZFCModel.{0}) : ∃ f, PackingKey V f := by
  have two : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have st := sub_bound (V.omega_ord.1 _ two)
  obtain ⟨K,sk,p⟩ := small_box (V.refl_bound V.omega) (V.refl_bound V.omega)
  obtain ⟨U,su,un⟩ := countable_pair_union sk (V.refl_bound V.omega)
  obtain ⟨A,sa,r⟩ := small_box st su
  obtain ⟨B,⟨f,mf,ij⟩,q⟩ := small_box st sa
  exact ⟨f,K,U,A,B,p,fun _ m => (un _).mpr (.inl m),fun _ m => (un _).mpr (.inr m),r,q,mf,ij⟩

theorem PackingKey.lift (pk : PackingKey V f) (bc : BaseChange V W ι) :
    PackingKey W (ι f) := by
  obtain ⟨K,U,A,B,p,k,u,r,q,m,j⟩ := pk
  refine ⟨ι K,ι U,ι A,ι B,?_,(bc.sub _ _).mpr k,?_,?_,?_,?_,bc.injOn m j⟩
  · rw [← bc.omega];exact bc.prod p
  · rw [← bc.omega];exact (bc.sub _ _).mpr u
  · rw [← bc.two];exact bc.prod r
  · rw [← bc.two];exact bc.prod q
  rw [← bc.omega];exact bc.map m

theorem PackingKey.pack (pk : PackingKey V f) (mh : V.Map h V.omega V.omega)
    (se : V.sub E V.omega) (mt : V.Map t V.omega V.omega) (mu : V.Map u V.omega V.omega) :
    ∃ y, V.Map y V.omega V.two ∧ ArgCode V f y h E t u := by
  obtain ⟨K,U,A,B,p,k,o,r,q,m,j⟩ := pk
  obtain ⟨P,sp,c⟩ := twin_pack r (join_sub (V:=V) (omega_graph p mh) k) (join_sub (V:=V) se o)
  obtain ⟨Q,sq,d⟩ := twin_pack r (join_sub (V:=V) (omega_graph p mt) k)
    (join_sub (V:=V) (omega_graph p mu) k)
  obtain ⟨T,st,e⟩ := twin_pack q sp sq
  obtain ⟨y,my,ev⟩ := mark_words m j st
  exact ⟨y,my,P,Q,T,ev,e,c,d⟩

def AnswerSpace (V : ZFCModel.{0}) (X : V.obj) :=
  ∃ K L, V.Product V.omega V.omega K ∧ V.Product V.two V.omegaOne L ∧ V.Product L K X

theorem answer_space (V : ZFCModel.{0}) : ∃ X, V.AtMost X V.omegaOne ∧ AnswerSpace V X := by
  have two : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  have om := small_omega one
  obtain ⟨K,sk,p⟩ := small_box (V.refl_bound V.omega) (V.refl_bound V.omega)
  obtain ⟨L,q⟩ := V.cartesian V.two V.omegaOne
  have sl := prod_size one q (ZFCModel.trans (sub_bound (V.omega_ord.1 _ two)) om) (V.refl_bound _)
  obtain ⟨X,r⟩ := V.cartesian L K
  exact ⟨X,prod_size one r sl (ZFCModel.trans sk om),K,L,p,q,r⟩

end
end IU11121.Spectra.FreshRows
