import IU11121RowsHeavyFormula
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def MeetsPositive (V : ZFCModel.{0}) (b μ H : V.obj) :=
  ∀ A, IU11121.Positive V.toSets b μ A → ∃ w, V.mem w A ∧ V.mem w H

def GenericHit (P : Presentation (InternalTree.order V.toSets κ Φ N))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (side : Bool) (d C J H : V.obj) (A : (extension P g₀).obj) :=
  ∃ w x y, V.mem w H ∧ DigitWord V N V.omega x ∧ V.Map y V.omega V.two ∧
    JointCode V d C V.omega J x y w ∧ BranchOf (extension P g₀) (check P g₀ x) A ∧
    ∃ q ∈ G₀, ∃ U r, InternalTree.Tree V.toSets κ Φ N q U r ∧
      ∀ s, V.mem s U → FitsOutput V side s x y

theorem hit_below [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets κ Φ N))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀) (ok : side = true → κ = .star)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (law : Data V L Z b c g μ) (full : MeetsPositive V b μ H)
    (me : V.mem e V.omega) (df : DigitWord V N e f)
    (hp : p ∈ G₀) (heavy : ForcesHeavy P p N e f τ) :
    GenericHit P g₀ side d C J H (g₀.name τ) := by
  obtain ⟨D₀,cut⟩ := V.cut P.carrier (push Φ (push N (push P.carrier (push P.edges (push τ
    (push d (push C (push J (V.env H)))))))))
    (fun z => HitDecision V κ side (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 0))
    (by apply dHitDecision std)
  obtain ⟨q,mq,hit⟩ := g₀.meet_below hp (g₀.ground D₀) (by
    intro u up
    have heavy' : ForcesHeavy P u N e f τ := fun G h m => heavy G h (h.weaker _ m _ up)
    obtain ⟨B,pos,good⟩ := named_hit std sc up.1 ok me df heavy' bk db jb law
    obtain ⟨w,mw,h⟩ := full _ pos
    obtain ⟨x,y,dx,my,code,q,U,r,cq,qu,tr,br,fit⟩ := good _ mw
    exact ⟨q,⟨cq,up.1,qu⟩,(cut _).mpr ⟨(P.valid _).mpr cq,w,x,y,U,r,h,dx,my,code,tr,
      (branch_decision P cq).mpr br,fit⟩⟩)
  obtain ⟨_,w,x,y,U,r,mw,dx,my,code,tr,dec,fit⟩ := (cut q).mp hit
  exact ⟨w,x,y,mw,dx,my,code,(branch_decision P (g₀.valid _ mq)).mp dec _ g₀ mq,q,mq,U,r,tr,fit⟩

theorem generic_hit [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets κ Φ N))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀) (ok : side = true → κ = .star)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (law : Data V L Z b c g μ) (full : MeetsPositive V b μ H)
    {e' f' A : (extension P g₀).obj} (me' : (extension P g₀).mem e' (extension P g₀).omega)
    (df' : DigitWord (extension P g₀) (check P g₀ N) e' f')
    (heavy : HeavyTree (extension P g₀) (check P g₀ N) e' f' A) :
    GenericHit P g₀ side d C J H A := by
  have h := ground_change P g₀
  obtain ⟨e,me,rfl⟩ := h.naturals me'
  obtain ⟨f,df,rfl⟩ := h.word_down sc.2.1 me df'
  obtain ⟨τ,ht⟩ := as_name g₀ A
  subst A
  obtain ⟨p,mp,force⟩ := local_heavy std sc P g₀ (τ:=τ) df heavy
  exact hit_below std sc P g₀ ok bk db jb law full me df mp force

end
end IU11121.Spectra.FreshRows
