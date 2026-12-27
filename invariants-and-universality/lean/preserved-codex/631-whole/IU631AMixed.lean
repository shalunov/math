import IU631AKeep
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


open InvariantsUniversality.Chapter6
theorem ordinal (k : (model M).ordinal K) : M.Ordinal K :=
  ⟨fun x hx => (k.1 x hx).1,fun x hx => (k.1 x hx).2,fun _ _ => ordChain k⟩

theorem sameClass (r : Real M) : IU631FO.cls r = InternalJ.cls r := by
  apply M.ext
  intro t
  rw [IU631FO.clsSpec,mem_cls]
  constructor
  · rintro ⟨x,rfl,h⟩
    rw [← mem_cls,(InternalJ.cls_eq r x).mpr h]
    exact cls_self x
  · rintro ⟨ht,n,k,m⟩
    let y : Real M := ⟨t,(M.power_spec _ _).mp ht⟩
    exact ⟨y,rfl,⟨n,k⟩,fun i hi => (bits_iff _ _ _).mpr (m _ i.ok (nlt hi))⟩

theorem allPairs (M : Model.{u}) (K x : M.obj) :
    IU631FO.AllPairs M K x ↔ M.mem x (ProdQ M K) := by
  rw [ProdQ,cart_spec]
  constructor
  · rintro ⟨a,r,ha,rfl⟩
    exact ⟨_,_,rfl,(mem_quot M _).mpr ⟨r,sameClass r⟩,ha⟩
  · rintro ⟨q,a,rfl,hq,ha⟩
    obtain ⟨r,rfl⟩ := (mem_quot M _).mp hq
    exact ⟨a,r,ha,by rw [sameClass]⟩

theorem bijFull (h : M.sub A P) (b : IU631FO.Bijection M P A g) : full M.mem A P := by
  have c {x y} (e : M.mem (M.ordered x y) g) : M.mem x P ∧ M.mem y A := by
    obtain ⟨u,v,a,d,k⟩ := b.1 _ e
    obtain ⟨rfl,rfl⟩ := op_inj k
    exact ⟨a,d⟩
  refine ⟨h,g,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨u,v,a,d,k⟩ := b.1 _ hx
    exact ⟨u,v,a,d,(op_iff _ _ _ _).mpr k⟩
  · intro x hx
    obtain ⟨y,d,l⟩ := b.2.1 _ hx
    exact ⟨y,⟨(c d).2,(app_iff _ _ _ _).mpr d⟩,fun _ e => l _ ((app_iff _ _ _ _).mp e.2)⟩
  · intro y hy
    obtain ⟨x,d,l⟩ := b.2.2 _ hy
    exact ⟨x,⟨(c d).1,(app_iff _ _ _ _).mpr d⟩,fun _ e => l _ ((app_iff _ _ _ _).mp e.2)⟩

theorem tri {a b c : M.obj} (ha : M.mem a X) (hb : M.mem b X) (hc : M.mem c X)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    triple M.mem X (IU631FO.triple M a b c) := by
  refine ⟨?_,a,b,c,ab,ac,bc,IU631FO.tripleMem M a b c⟩
  intro t ht
  rcases (IU631FO.tripleMem _ _ _ _ _).mp ht with rfl|rfl|rfl <;> assumption

theorem mixedCover (ad : AD M) (a : Arithmetic M K) (p : (model M).partition M.omega K P)
    {W : M.obj} (hw : Witness M (three M) (ProdQ M K) W)
    (hb : full M.mem B K) {γ : M.obj} (hγ : M.mem γ K) :
    ∃ t q T, InjTuple M (three M) (ProdQ M K) t ∧ app M.mem W t (M.ordered q γ) ∧
      Window (three M) B P T ∧ ∀ i, M.mem i (three M).v → M.mem (snd M (read M t i)) T := by
  obtain ⟨g,bg⟩ := blockGraph p
  obtain ⟨D,hD,b⟩ := keep a g hb
  have l : IU631FO.Linear M K := by
    intro x y hx hy
    rcases chain a hx hy with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)
  have u : IU631FO.Functional M W := fun _ _ _ e d =>
    (read_spec hw.1 ((app_iff _ _ _ _).mpr e)).symm.trans
      (read_spec hw.1 ((app_iff _ _ _ _).mpr d))
  obtain ⟨z,_,_,r⟩ := IU631FO.native_mixed_subset ad l
    (IU631FO.singleToCharts (IU631FO.PairTest.index_constancy ad l)) g u
  obtain ⟨sub,E,hE,o⟩ := hD
  have e : IU631FO.TagEmbedding M K E := ⟨canonG hE,
    fun _ hx => sub _ (atG hE hx).1,fun _ _ => bijInj hE o⟩
  obtain ⟨C,A,H,c,_,s,d,h⟩ := r E e
  have cQ : C = ProdQ M K := M.ext _ _ (fun i => (c i).trans (allPairs M K i))
  subst C
  have f := bijFull s d
  obtain ⟨t,ht,hit⟩ := hw.2 A f _ ((allPairs M K _).mp ⟨γ,z,hγ,rfl⟩)
  obtain ⟨i,j,k⟩ := first (refl (three M))
  obtain ⟨ij,ik,jk⟩ := distinct (refl _) ht
  have wh := (app_iff _ _ _ _).mp hit
  rw [tupleThree ht] at wh
  obtain ⟨v,w,y,hv,hw',hy,vw,vy,_,_,_,vi,wj,yk⟩ := h _ _ _ _
    (atG ht.1 i).1 (atG ht.1 j).1 (atG ht.1 k).1 ij ik jk hγ wh
  have ret {x} (hr : IU631FO.Retained M K E x) : M.mem x D := by
    obtain ⟨t,ht,rfl⟩ := hr
    exact (atG hE ht).1
  obtain ⟨I,hi,iv,_⟩ := p.2.2 _ (sub _ (ret hv))
  obtain ⟨X,ex⟩ := sep (M:=M) B (p:=fun t => M.mem t I) (by fo)
  have ins {x} (hx : M.mem x B) (eq : IU631FO.block M g v = IU631FO.block M g x) :
      M.mem x X := (ex _).mpr ⟨hx,bg _ _ (sub _ (ret hv)) (hb.1 _ hx) eq I hi iv⟩
  obtain ⟨bv,x₁,x₂,b₁,b₂,n₁,n₂,n₃,e₁,e₂⟩ := b _ (ret hv)
  have vX := ins bv rfl
  obtain ⟨q,hq,_⟩ := fromSize (threeSize (tri vX (ins b₁ e₁) (ins b₂ e₂) n₁ n₂ n₃))
  obtain ⟨T,m,mt⟩ := padTags (M:=M) (X:=X) (n:=three M) ⟨q,hq⟩ t (by
    intro l hl
    rcases threeCases hl with rfl|rfl|rfl
    · rw [vi,sndOp]; exact vX
    · rw [wj,sndOp]; exact ins (b _ (ret hw')).1 vw
    · rw [yk,sndOp]; exact ins (b _ (ret hy)).1 vy)
  exact ⟨t,_,T,inj_mono ht s,hit,⟨⟨fun _ r => ((ex _).mp (m.1 _ r)).1,m.2⟩,
    I,hi,fun _ r => ((ex _).mp (m.1 _ r)).2⟩,mt⟩

theorem lowNec (ad : AD M) (k : (model M).ordinal K) (o : M.mem M.omega K)
    (init : ∀ a, M.mem a K → ¬ (model M).full K a)
    (p : (model M).partition M.omega K P)
    (h : ∃ W, Witness M (three M) (ProdQ M K) W) : ∃ f, Rule (three M) K P f := by
  obtain ⟨W,hw⟩ := h
  exact readBack (ordinal k) ((k.1 _ o).1 _ M.infinity.1.1) hw
    (fun _ hb _ hγ => mixedCover ad (arithmetic k o init) p hw hb hγ)

end IU631Arbitrary
