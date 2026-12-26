import IU841CoinCut
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

open IU822Internal.DiagProb
variable {μ f S a : M}

theorem ordered822 (p x y : M) : IU822Internal.orderedPair p x y ↔ op x y p := by
  unfold IU822Internal.orderedPair IU822Internal.pairSet
  simp only [memDef]
  rfl

theorem seriesUnion (h : d.ZF) (cv : unitCut v)
    (fs : fn d.N (IU842.cut d.z d.w) S)
    (eq : ∀ x y, fraction x y → (IU822Internal.app v x y ↔
      ∃ i p, IU822Internal.nat i ∧ IU822Internal.app S i p ∧ IU822Internal.app p x y)) :
    IU842.unionSeq d.w S v := by
  simp only [fraction822 h,app822,nat822 h] at eq
  intro t
  constructor
  · intro tv
    obtain ⟨x,y,nx,ny,op⟩ := (unitCut822 h cv).1 t tv
    obtain ⟨i,p,ni,ip,u,hp,ou⟩ := (eq x y ⟨nx,ny⟩).mp ⟨t,tv,op⟩
    exact ⟨i,p,ni,ip,h.pairUnique ou op ▸ hp⟩
  · rintro ⟨i,p,_,ip,tp⟩
    obtain ⟨x,y,nx,ny,op⟩ := (apTyped fs.1 ip).2.1 t tp
    obtain ⟨u,uv,ou⟩ := (eq x y ⟨nx,ny⟩).mpr ⟨i,p,(apTyped fs.1 ip).1,ip,t,tp,op⟩
    exact h.pairUnique ou op ▸ uv

theorem partial822 (h : d.ZF) (ps : partialSums μ f S)
    (hf : fn d.N d.bor f) {B : M} (hm : fn d.bor (el B) μ)
    (cu : ∀ a v, ap μ a v → unitCut v) :
    IU842.partialSums d.z d.w μ f S := by
  unfold partialSums at ps
  simp only [seq822 h,nat822 h,succ822,app822] at ps
  obtain ⟨⟨D,g⟩,uc,⟨o,ho,so⟩,step⟩ := ps
  obtain rfl := IU822Internal.zf_zero_unique (zf822 h) ho (zero822 h)
  refine ⟨⟨?_,(fn842.mpr g).2⟩,so,?_⟩
  · intro p hp
    obtain ⟨i,t,hi,_,op⟩ := g.1 p hp
    exact ⟨i,t,hi,unitCut822 h (uc i t hi ⟨p,hp,op⟩),op⟩
  · intro i j a x y r sj ia ax iy jr
    have ni := (apTyped hf.1 ia).1
    obtain ⟨b,u,v,w,ib,bu,iv,jw,t⟩ := step i j ni sj
    obtain rfl := apUnique hf ib ia
    obtain rfl := apUnique hm bu ax
    obtain rfl := apUnique g iv iy
    obtain rfl := apUnique g jw jr
    exact sum822 h (uc _ _ ni iv) (cu _ _ bu) (uc _ _ (nextN h ni sj) jw) t

theorem coinLaw (h : d.Inputs K) (hp : IU822Internal.borelProbability μ) :
    IU842.law d.z d.w d.bor μ := by
  obtain ⟨D,B,hD,hg,cu,norm,series⟩ := hp
  have eq : el D = d.bor := funext fun a =>
    propext ((memDef _ _).symm.trans ((hD.2 a).trans (bor822 h a)))
  have fm' := (graph822 _ _ _).mp hg
  rw [eq] at fm'
  have ca : ∀ a v, ap μ a v → unitCut v :=
    fun a v av => cu _ _ ((hD.2 _).mpr ((bor822 h _).mpr (apTyped fm'.1 av).1))
      ((app822 _ _ _).mpr av)
  apply ((zf842 h.zf).law_iff_countablyAdditive (nativeBor h).2).mpr
  refine ⟨⟨?_,(fn842.mpr fm').2⟩,?_,?_⟩
  · intro p hp'
    obtain ⟨a,v,ha,_,op⟩ := fm'.1 p hp'
    exact ⟨a,v,ha,unitCut822 h.zf (ca a v ⟨p,hp',op⟩),op⟩
  · obtain ⟨_,_,o,_,_,_,ho,_,_,oz⟩ := norm
    obtain rfl := IU822Internal.zf_zero_unique (zf822 h.zf) ho (zero822 h.zf)
    exact (app822 _ _ _).mp oz
  · intro f a r hf dis un ar
    have ff : fn d.N d.bor f := fn842.mp hf
    have fd : fn d.N (el D) f := by rw [eq]; exact ff
    have ds : disjointSequence f := by
      simp only [disjointSequence,nat822 h.zf,app822,memDef]
      exact fun i j _ _ ij a b ia jb => dis i j a b ia jb ij
    obtain ⟨A,v,S,ua,av,ps,uv⟩ := series f ((seq822 h.zf _ _).mpr fd) ds
    have ua' := (union822 h.zf fd _).mp ua
    obtain rfl := h.zf.unique ua' ((toUn ff).mp un)
    have av' := (app822 _ _ _).mp av
    obtain rfl := apUnique fm' av' ar
    have sp := partial822 h.zf ps ff fm' ca
    exact ⟨S,sp,seriesUnion h.zf (ca _ _ av') (fn842.mp sp.1) uv⟩

theorem rationalGrid (h : d.Inputs K) {n k : M} (nn : d.N n) (ik : ap d.I n k)
    (rv : rationalValue v d.o k) :
    v = (grid h ⟨n,nn⟩ 1).val := by
  let i : NatI h.zf := ⟨n,nn⟩
  apply (gridCodeIff h i 1 _).mp
  refine ⟨k,ik,unitCut822 h.zf rv.1,?_⟩
  intro a b ab
  rw [oneVal h.zf]
  exact (app822 _ _ _).symm.trans ((rv.2.2 a b ((fraction822 h.zf _ _).mpr ab)).trans
    (ratio822 h.zf ab ((fraction822 h.zf _ _).mp rv.2.1)))

theorem coinProb (h : d.Inputs K) (hp : IU822Internal.borelProbability μ) :
    IU842.prob d.z d.w d.bor d.C μ := by
  refine ⟨coinLaw h hp,?_⟩
  obtain ⟨_,_,_,_,_,⟨C,v,o,b,hC,cv,ho,sb,rv,_⟩,_⟩ := hp
  have e := h.zf.ext C d.C fun x => (memDef _ _).symm.trans ((hC x).trans (binary822 h _))
  subst C
  obtain rfl := IU822Internal.zf_zero_unique (zf822 h.zf) ho (zero822 h.zf)
  obtain rfl := h.zf.unique ((succ822 _ _).mp sb) h.zf.one
  have eq := rationalGrid h h.zf.inductiveNat.1 h.unitCode.2.1 rv
  have gv := gridUnit h 0
  rw [denomZero] at gv
  change v = (grid h 0 1).val at eq
  rw [gv] at eq
  exact ⟨v,eq.symm ▸ Mass.isOne,(app822 _ _ _).mp cv⟩
end
end IU841.Link
