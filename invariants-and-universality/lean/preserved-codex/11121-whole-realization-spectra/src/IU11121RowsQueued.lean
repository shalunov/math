import IU11121RowsSimultaneous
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

def ListedSupport (V : ZFCModel.{0}) (p S a : V.obj) :=
  (∀ i, V.mem i S ↔ Dom V.toSets p i) ∧ V.Map a S V.omega ∧ V.InjOn a S

theorem listed_support (sp : Supported V J p) :
    ∃ S a, ListedSupport V p S a := by
  obtain ⟨S,X,_,⟨a,ma,inj⟩,mp⟩ := sp
  exact ⟨S,a,fun i => ⟨fun m => ⟨_,(mp.2 _ m).2⟩,
    fun ⟨_,h⟩ => (pair_domain mp h).1⟩,ma,inj⟩

theorem initial_list (li : ListedSupport V p S a) (mn : V.mem n V.omega) :
    ∃ T, V.sub T S ∧ FiniteSet V T ∧
      ∀ i y, V.atPair a i y → V.mem y n → V.mem i T := by
  obtain ⟨T,hT⟩ := V.cut S (push a (V.env n))
    (fun z => ∃ y, V.atPair (z 1) (z 0) y ∧ V.mem y (z 2)) (by sets16410)
  have sub : V.sub T S := fun _ m => ((hT _).mp m).1
  refine ⟨T,sub,finite_of_bound ?_ (finite_num V mn),fun i y h m =>
    (hT _).mpr ⟨(pair_domain li.2.1 h).1,y,h,m⟩⟩
  obtain ⟨f,mf,eq⟩ := restrict_map li.2.1 sub
  refine ⟨f,⟨mf.1,?_⟩,?_⟩
  · intro i mi
    obtain ⟨y,k,my⟩ := ((hT i).mp mi).2
    refine ⟨?_,(mf.2 i mi).2⟩
    rw [eq _ mi,map_at li.2.1 (show V.atPair a i y from k)]
    exact my
  intro i j mi mj h
  rw [eq _ mi,eq _ mj] at h
  exact li.2.2 i j (sub _ mi) (sub _ mj) h

def Queued (V : ZFCModel.{0}) (f n T : V.obj) :=
  ∀ l p F h a S B, V.atPair f l (stageRecord V p F h a S B) →
    ∀ i y, V.atPair a i y → V.mem y n → V.mem i T

def ListedRows (V : ZFCModel.{0}) (f n J : V.obj) :=
  ∀ l, V.mem l n → ∃ p F h a S B, V.atPair f l (stageRecord V p F h a S B) ∧
    ListedSupport V p S a ∧ V.sub S J

theorem queued_finite (mf : V.Map f n X) (mn : V.mem n V.omega) (rows : ListedRows V f n J) :
    ∃ T, V.sub T J ∧ FiniteSet V T ∧ Queued V f n T := by
  obtain ⟨R,rr⟩ := V.relate n (V.power J) (push f (V.env n))
    (fun z => ∃ p F h a S B, V.atPair (z 2) (z 0) (stageRecord V p F h a S B) ∧
      ∀ i y, V.atPair a i y → V.mem y (z 3) → V.mem i (z 1)) (by
        repeat' first | apply recordPairD | apply D.some | apply D.both | apply D.every |
          apply D.atPair | apply D.imp | apply D.atom)
  obtain ⟨T,sub,fin,all⟩ := collect_finite (R:=R) (D:=J) (finite_num V mn) (by
    intro l ml
    obtain ⟨p,F,h,a,S,B,m,li,sj⟩ := rows l ml
    obtain ⟨t,st,ft,x⟩ := initial_list li mn
    have u := join_sub (V:=V) st sj
    exact ⟨t,u,ft,(rr.2 _ _ ml ((V.laws.power_spec _ _).mpr u)).mpr
      ⟨p,F,h,a,S,B,m,x⟩⟩)
  refine ⟨T,sub,fin,?_⟩
  intro l p F h a S B m i y k yn
  have ml := (pair_domain mf m).1
  obtain ⟨t,st,hit⟩ := all _ ml
  obtain ⟨p',F',h',a',S',B',m',x⟩ := (rr.2 _ _ ml
    ((V.laws.power_spec _ _).mpr (join_sub (V:=V) st sub))).mp hit
  obtain ⟨_,_,_,rfl,_,_⟩ := record_inj ((map_at mf m).symm.trans (map_at mf m'))
  exact st _ (x _ _ k yn)

end
end IU11121.Spectra.FreshRows
