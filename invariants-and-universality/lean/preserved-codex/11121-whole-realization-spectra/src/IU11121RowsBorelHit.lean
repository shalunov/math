import IU11121RowsCodeTransfer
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

theorem borel_hit [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets κ Φ N))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀) (ok : side = true → κ = .star)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (law : Data V L Z b c g μ)
    (sub : V.sub H Z) (full : MeetsPositive V b μ H)
    {Z' b' c' g' μ' A : (extension P g₀).obj}
    (out : Data (extension P g₀) (check P g₀ J) Z' b' c' g' μ')
    (pos : IU11121.Positive (extension P g₀).toSets b' μ' A) :
    ∃ w u x y, V.mem w H ∧ V.mem w Z ∧ V.Map u J V.two ∧ V.sub u w ∧
      (extension P g₀).mem (check P g₀ u) A ∧ DigitWord V N V.omega x ∧ V.Map y V.omega V.two ∧
      CodesDigits V d C V.omega x u ∧ JointCode V d C V.omega J x y w ∧
      ∃ q ∈ G₀, ∃ U r, InternalTree.Tree V.toSets κ Φ N q U r ∧
        ∀ s, V.mem s U → FitsOutput V side s x y := by
  let M := extension P g₀
  let ι := check P g₀
  have h : BaseChange V M ι := ground_change P g₀
  have st : StandardApp M := normalized P g₀
  have bk' := h.book sc bk
  have db' := h.domain bk.1 db
  obtain ⟨S,cl,sa,ps⟩ := compact_part out pos
  obtain ⟨T,tr⟩ := coded_tree st (ι N) (ι d) (ι C) S
  obtain ⟨i,f,mi,df,heavy⟩ := heavy_tree st (h.scale sc) bk' db' out ps tr
  obtain ⟨w,x,y,mw,dx,my,code,br,cond⟩ :=
    generic_hit std sc P g₀ ok bk db jb law full mi df heavy
  obtain ⟨u,mu,uw,xu⟩ := code.1
  have mu' : M.Map (ι u) (ι J) M.two := by rw [← h.two];exact h.map mu
  have hit := branch_returns st bk' db' out cl tr (h.full_word sc dx) mu' (h.code bk db dx mu xu) br
  exact ⟨w,u,x,y,mw,sub _ mw,mu,uw,sa _ hit,dx,my,xu,code,cond⟩

theorem graph_borel_hit [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets .star Φ N))
    (g₀ : Generic (InternalTree.order V.toSets .star Φ N) G₀)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (jb : JointBits V d V.omega L) (law : Data V L Z b c g μ)
    {Z' b' c' g' μ' : (extension P g₀).obj}
    (out : Data (extension P g₀) (check P g₀ J) Z' b' c' g' μ') :
    ∃ F, StarMatrix (extension P g₀) (check P g₀ N) F ∧
      ∀ H, V.sub H Z → MeetsPositive V b μ H →
        ∀ A, IU11121.Positive (extension P g₀).toSets b' μ' A →
          ∃ w u x y, V.mem w H ∧ V.mem w Z ∧ V.Map u J V.two ∧ V.sub u w ∧
            (extension P g₀).mem (check P g₀ u) A ∧ DigitWord V N V.omega x ∧
            V.Map y V.omega V.two ∧ CodesDigits V d C V.omega x u ∧
            JointCode V d C V.omega J x y w ∧
            MatrixValue (extension P g₀) F (check P g₀ x) (check P g₀ y) := by
  obtain ⟨F,mat⟩ := generic_matrix std sc P g₀
  have h := ground_change P g₀
  refine ⟨F,star_matrix sc g₀ h mat,?_⟩
  intro H hz full A pos
  obtain ⟨w,u,x,y,mw,wz,mu,uw,hit,dx,my,xu,code,q,mq,U,r,tree,fit⟩ :=
    borel_hit std sc P g₀ (side:=true) (fun _ => rfl) bk db jb law hz full out pos
  exact ⟨w,u,x,y,mw,wz,mu,uw,hit,dx,my,xu,code,fits_matrix sc g₀ h mat dx my mq tree fit⟩

end
end IU11121.Spectra.FreshRows
