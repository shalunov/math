import IU841LawMap

/-! The result of applying the public theorem on this exact quotient,
with Borel laws and compacta on the original graph carrier. The remaining
numeric conversion is explicit in the use of IU842.cut here. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {P f g r m : M}

def cutRep (d : Data M) (m : M) :=
  IU842.law d.z d.w (IU842.allY d.Y) m ∧
    ∃ ρ, IU842.law d.z d.w d.bor ρ ∧ ∀ a v, ap m a v →
      ∃ u l, ap ρ u v ∧ ap ρ l v ∧
        (∀ x, E x u → ∃ y, ap d.q x y ∧ E y a) ∧
        (∀ x y, ap d.q x y → E y a → E x l)

theorem rep842 (h : d.Inputs K) (c : Chart d P f g) (mq : moved d d.q r) :
    IU842.rep d.z d.w P d.Y r m ↔ cutRep d m := by
  have fg : ∀ x y, ap f x y ↔ ap g y x :=
    fun x y => (c.forward _ _).trans (c.reverse _ _).symm
  constructor
  · rintro ⟨mm,t,lt,rt⟩
    obtain ⟨p,lp,tr⟩ := lawG h c lt
    refine ⟨mm,p,lp,?_⟩
    intro a v av
    obtain ⟨U,V,uv,vv,br⟩ := rt a v av
    obtain ⟨u,iu,bu⟩ := borF h c _ (lt.1.typed uv).1
    obtain ⟨l,il,bl⟩ := borF h c _ (lt.1.typed vv).1
    refine ⟨u,l,(tr _ _ _ bu (invOther c.toSubset c.toGraph fg (lt.1.typed uv).1.1 iu)).mpr uv,
      (tr _ _ _ bl (invOther c.toSubset c.toGraph fg (lt.1.typed vv).1.1 il)).mpr vv,?_,?_⟩
    · intro x xu
      obtain ⟨b,xb,bu'⟩ := (iu x).mp xu
      obtain ⟨y,⟨_,xy⟩,_⟩ := h.quotientMap.2 x (apTyped c.toSubset.1 xb).1
      have by' := (mq b y).mpr ⟨x,(c.forward _ _).mp xb,xy⟩
      exact ⟨y,xy,(br b y by').1 bu'⟩
    · intro x y xy ya
      obtain ⟨b,⟨_,xb⟩,_⟩ := c.toSubset.2 x (apTyped h.quotientMap.1 xy).1
      have by' := (mq b y).mpr ⟨x,(c.forward _ _).mp xb,xy⟩
      exact (il x).mpr ⟨b,xb,(br b y by').2 ya⟩
  · rintro ⟨mm,p,lp,rp⟩
    obtain ⟨t,lt,tr⟩ := lawF h c lp
    refine ⟨mm,t,lt,?_⟩
    intro a v av
    obtain ⟨u,l,uv,lv,lo,up⟩ := rp a v av
    obtain ⟨U,iU,bU⟩ := borG h c _ (lp.1.typed uv).1
    obtain ⟨V,iV,bV⟩ := borG h c _ (lp.1.typed lv).1
    have gf : ∀ x y, ap g x y ↔ ap f y x := fun x y => (fg _ _).symm
    refine ⟨U,V,(tr _ _ _ bU (invOther c.toGraph c.toSubset gf (lp.1.typed uv).1.1 iU)).mpr uv,
      (tr _ _ _ bV (invOther c.toGraph c.toSubset gf (lp.1.typed lv).1.1 iV)).mpr lv,?_⟩
    intro b y by'
    obtain ⟨x,cb,xy⟩ := (mq _ _).mp by'
    have bx := (c.reverse _ _).mpr cb
    constructor
    · intro bU'
      obtain ⟨y',xy',ya⟩ := lo x ((invMem c.toGraph iU bx).mp bU')
      exact apUnique h.quotientMap xy' xy ▸ ya
    · exact fun ya => (iV _).mpr ⟨x,bx,up x y xy ya⟩

def cutPrior (d : Data M) := IU842.prob d.z d.w (IU842.allY d.Y) d.Y
def cutAvoidance (d : Data M) :=
  ∀ τ, cutPrior d τ → (∀ m, cutRep d m → IU842.leM m τ → ap m d.Y d.z) →
    ∀ ρ ε, IU842.prob d.z d.w d.bor d.C ρ → IU842.cut d.z d.w ε → ε ≠ d.z →
      ∃ k a r s u, d.compact k ∧ ap ρ k r ∧ IU842.plus d.z d.w r ε s ∧
        IU842.one d.z d.w u ∧ sub u s ∧ u ≠ s ∧
        spec a (fun y => ∃ x, E x k ∧ ap d.q x y) ∧ ap τ a d.z

theorem comparison842 (h : d.Inputs K) (κ : M) (pk : cutPrior d κ) :
    (∃ R, cutRep d R ∧ IU842.leM R κ ∧
      ∀ m, cutRep d m → IU842.leM m κ → IU842.leM m R) ∧ cutAvoidance d := by
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨q,mq,fq,count⟩ := quotient842 h c.space
  have th := IU842.printed_internal_raw_comparisons_8_4_2.{u}
  rw [IU842.printed_def] at th
  obtain ⟨⟨R,rr,rk,best⟩,av⟩ := th M d.z d.w (zf842 h.zf) (ad842 h.zf h.ad)
    P d.Y q κ c.space fq count pk
  refine ⟨⟨R,(rep842 h c mq).mp rr,rk,fun m rm => best m ((rep842 h c mq).mpr rm)⟩,?_⟩
  intro τ pt sing ρ ε pr ce ne
  obtain ⟨p,lp,tr⟩ := lawF h c pr.1
  obtain ⟨v,one,cv⟩ := pr.2
  have prob : IU842.prob d.z d.w (IU842.bor d.w P) P p :=
    ⟨lp,v,one,(tr _ _ _ ((zf842 h.zf).borelField P).full (invWhole c.toSubset)).mpr cv⟩
  obtain ⟨A,a,r,s,u,ck,ar,add,ou,us,ns,im,ta⟩ :=
    av τ pt (fun m rm => sing m ((rep842 h c mq).mp rm)) p ε prob ce ne
  obtain ⟨k,iv,_⟩ := borF h c A (lp.1.typed ar).1
  exact ⟨k,a,r,s,u,compactF h c ck iv,(tr _ _ _ (lp.1.typed ar).1 iv).mp ar,
    add,ou,us,ns,fun y => (im y).trans (imageF c mq iv y),ta⟩
end IU841.Link
