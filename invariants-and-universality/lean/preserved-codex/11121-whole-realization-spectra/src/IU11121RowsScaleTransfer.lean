import IU11121RowsHalfWords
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

theorem BaseChange.addNat (h : BaseChange V W ι) (add : NatAdd V.toSets x y z) :
    NatAdd W.toSets (ι x) (ι y) (ι z) := by
  obtain ⟨nz,a,b,dis,un,xa,yb⟩ := add
  refine ⟨(h.nat _).mpr nz,_,_,?_,?_,h.equinum xa,h.equinum yb⟩
  · intro w ma mb
    obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp ma
    exact dis _ mi ((h.mem _ _).mp mb)
  intro v
  rw [h.members,h.members,h.members]
  constructor
  · rintro ⟨i,mi,rfl⟩
    exact ((un _).mp mi).imp (fun m => ⟨_,m,rfl⟩) (fun m => ⟨_,m,rfl⟩)
  rintro (⟨i,mi,rfl⟩|⟨i,mi,rfl⟩)
  · exact ⟨_,(un _).mpr (.inl mi),rfl⟩
  exact ⟨_,(un _).mpr (.inr mi),rfl⟩

theorem BaseChange.mulNat (h : BaseChange V W ι) (mul : NatMul V.toSets x y z) :
    NatMul W.toSets (ι x) (ι y) (ι z) := by
  obtain ⟨nz,a,pr,eq⟩ := mul
  exact ⟨(h.nat _).mpr nz,_,h.prod pr,h.equinum eq⟩

theorem BaseChange.space (h : BaseChange V W ι) (ma : V.mem a V.omega)
    (sp : ∀ f, V.mem f A ↔ V.Map f a b) :
    ∀ f, W.mem f (ι A) ↔ W.Map f (ι a) (ι b) := by
  intro f
  constructor
  · intro m
    obtain ⟨u,mu,rfl⟩ := (h.members _ _).mp m
    exact h.map ((sp _).mp mu)
  intro mf
  obtain ⟨u,mu,rfl⟩ := h.finite_map (h.finite (finite_num V ma)) mf
  exact (h.mem _ _).mpr ((sp _).mpr mu)

theorem BaseChange.powNat (h : BaseChange V W ι) (pw : powerNat V.toSets x y z) :
    powerNat W.toSets (ι x) (ι y) (ι z) := by
  obtain ⟨nx,ny,nz,A,sp,eq⟩ := pw
  exact ⟨(h.nat _).mpr nx,(h.nat _).mpr ny,(h.nat _).mpr nz,_,h.space ny sp,h.equinum eq⟩

theorem BaseChange.numC (h : BaseChange V W ι) (n : ℕ) :
    ι (numeral V.toSets n) = numeral W.toSets n := by
  induction n with
  | zero => exact h.empty
  | succ n ih => rw [numeral,numeral,h.succ,ih]

theorem BaseChange.growth (h : BaseChange V W ι) (gr : Growth V.toSets k x y) :
    Growth W.toSets (ι k) (ι x) (ι y) := by
  obtain ⟨a,b,c,w,r,s,t,u,j,l,m,n,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,e₁₀,e₁₁,e₁₂,lt⟩ := gr
  refine ⟨ι a,ι b,ι c,ι w,ι r,ι s,ι t,ι u,ι j,ι l,ι m,ι n,?_⟩
  rw [← h.numC,← h.numC,← h.two,← h.succ,← h.succ]
  exact ⟨h.addNat e₁,h.addNat e₂,h.powNat e₃,h.powNat e₄,h.addNat e₅,h.powNat e₆,
    h.powNat e₇,h.mulNat e₈,h.addNat e₉,h.powNat e₁₀,h.powNat e₁₁,h.mulNat e₁₂,(h.mem _ _).mpr lt⟩

theorem BaseChange.scale (h : BaseChange V W ι) (sc : Scale V.toSets Φ N) :
    Scale W.toSets (ι Φ) (ι N) := by
  obtain ⟨⟨Y,mf⟩,mn,rows⟩ := sc
  refine ⟨⟨ι Y,by rw [← h.omega];exact h.map mf⟩,by rw [← h.omega]; exact h.map mn,?_⟩
  intro j mj
  obtain ⟨i,mi,rfl⟩ := h.naturals mj
  rw [h.app mf mi,h.app mn mi]
  obtain ⟨m,⟨u,ad,pw⟩,gr,e,n,pn,sub,lt,p⟩ := rows i mi
  have step := V.laws.infinity.1.2 _ mi
  refine ⟨by rw [← h.omega];exact h.map m,⟨ι u,?_⟩,?_,ι e,ι n,?_⟩
  · rw [← h.numC,← h.two,← h.empty,h.app m V.laws.infinity.1.1]
    exact ⟨h.addNat ad,h.powNat pw⟩
  · intro t mt
    obtain ⟨a,ma,rfl⟩ := h.naturals mt
    rw [← h.succ,h.app m ma,h.app m (V.laws.infinity.1.2 _ ma)]
    exact h.growth (gr _ ma)
  rw [← h.succ,h.app m step,← h.two,← h.succ]
  exact ⟨h.powNat pn,(h.sub _ _).mpr sub,(h.mem _ _).mpr lt,h.powNat p⟩

end
end IU11121.Spectra.FreshRows
