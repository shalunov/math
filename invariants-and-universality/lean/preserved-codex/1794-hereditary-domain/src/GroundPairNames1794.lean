import AllNamePower1794

/-! Collect the names of ordered pairs over a whole ground domain by
replacement, with bounded definitions of all intermediate names. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {T L N : Obj.{u}}

def Double (C a b u : Obj.{u}) :=
  (∀ w ∈ u, ∃ p ∈ C, w.Equiv (pairSet a p) ∨ w.Equiv (pairSet b p)) ∧
    ∀ p ∈ C, pairSet a p ∈ u ∧ pairSet b p ∈ u

theorem Double.exists (d : Ground V) (hc : C ∈ V) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ u ∈ V, Double C a b u := by
  obtain ⟨u,hu,h⟩ := d.product (d.pair ha hb) hc
  refine ⟨u,hu,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,p,hp,ew⟩ := (h w).mp hw
    exact ⟨_,hp,Or.imp (fun e => ew.trans (pairSet_congr e (.refl _)))
      (fun e => ew.trans (pairSet_congr e (.refl _))) (PSet.mem_pair.mp hx)⟩
  · exact fun p hp => ⟨(h _).mpr ⟨_,PSet.mem_pair.mpr (.inl (.refl _)),_,hp,.refl _⟩,
      (h _).mpr ⟨_,PSet.mem_pair.mpr (.inr (.refl _)),_,hp,.refl _⟩⟩

theorem Double.congr {a' b' : Obj.{u}} (h : Double C a b x) (h' : Double C a' b' y)
    (ea : a.Equiv a') (eb : b.Equiv b') : x.Equiv y := by
  have aux {a b a' b' x y : Obj.{u}} (h : Double C a b x) (h' : Double C a' b' y)
      (ea : a.Equiv a') (eb : b.Equiv b') (w) (hw : w ∈ x) : w ∈ y := by
    obtain ⟨p,hp,e|e⟩ := h.1 _ hw
    · exact (PSet.Mem.congr_left (e.trans (pairSet_congr ea (.refl _)))).mpr (h'.2 _ hp).1
    · exact (PSet.Mem.congr_left (e.trans (pairSet_congr eb (.refl _)))).mpr (h'.2 _ hp).2
  exact PSet.Mem.ext fun w => ⟨aux h h' ea eb w,aux h' h ea.symm eb.symm w⟩

theorem Double.name (h : Double C a b x) (na : IsName C a) (nb : IsName C b) : IsName C x := by
  apply intro_name
  intro w hw
  obtain ⟨p,hp,e|e⟩ := h.1 _ hw
  · exact ⟨_,na,_,hp,e⟩
  · exact ⟨_,nb,_,hp,e⟩

theorem Double.value (h : Double C a b x) (hg : SetGeneric V C R g) :
    (evalAt C g x).Equiv {evalAt C g a,evalAt C g b} := by
  apply PSet.Mem.ext
  intro z
  rw [eval_edge,PSet.mem_pair]
  constructor
  · rintro ⟨y,p,_,_,he,ez⟩
    obtain ⟨_,_,e|e⟩ := h.1 _ he
    · exact .inl (ez.trans (eval_congr _ _ (groundPair_inj e).1))
    · exact .inr (ez.trans (eval_congr _ _ (groundPair_inj e).1))
  · obtain ⟨p,hp⟩ := hg.2.1
    have hpc := PSet.subset_iff.mp hg.1 hp
    rintro (e|e)
    · exact ⟨_,_,hpc,hp,(h.2 _ hpc).1,e⟩
    · exact ⟨_,_,hpc,hp,(h.2 _ hpc).2,e⟩

def PK (L C a b z : Obj.{u}) :=
  ∃ i ∈ L, ∃ j ∈ L, Double C a a i ∧ Double C a b j ∧ Double C i j z

theorem PK.congr {a' b' : Obj.{u}} (h : PK L C a b x) (h' : PK L C a' b' y)
    (ea : a.Equiv a') (eb : b.Equiv b') : x.Equiv y := by
  obtain ⟨_,_,_,_,u,v,z⟩ := h
  obtain ⟨_,_,_,_,u',v',z'⟩ := h'
  exact z.congr z' (u.congr u' ea ea) (v.congr v' ea eb)

theorem PK.name (h : PK L C a b z) (na : IsName C a) (nb : IsName C b) : IsName C z := by
  obtain ⟨_,_,_,_,u,v,w⟩ := h
  exact w.name (u.name na na) (v.name na nb)

theorem PK.value (h : PK L C a b z) (hg : SetGeneric V C R g) :
    (evalAt C g z).Equiv (pairSet (evalAt C g a) (evalAt C g b)) := by
  obtain ⟨i,_,j,_,u,v,w⟩ := h
  have one : (evalAt C g i).Equiv {evalAt C g a} := by
    apply (u.value hg).trans
    apply PSet.Mem.ext
    intro x
    rw [PSet.mem_pair,PSet.mem_singleton,or_self]
  have two := v.value hg
  apply (w.value hg).trans
  apply PSet.Mem.ext
  intro x
  rw [pairSet,PSet.mem_pair,PSet.mem_pair]
  exact or_congr ⟨fun e => e.trans one,fun e => e.trans one.symm⟩
    ⟨fun e => e.trans two,fun e => e.trans two.symm⟩

set_option maxHeartbeats 1600000 in
theorem pair_pool (d : Ground V) (hc : C ∈ V) (ht : T ∈ V) :
    ∃ L ∈ V, ∃ N ∈ V, ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ N, PK L C x y z := by
  obtain ⟨D,hd,hD⟩ := d.product ht hc
  obtain ⟨L,hl,hL⟩ := d.power hd
  have get (x) (hx : x ∈ T) (y) (hy : y ∈ T) : ∃ i ∈ L, Double C x y i := by
    obtain ⟨i,hi,fi⟩ := Double.exists d hc (d.trans ht hx) (d.trans ht hy)
    refine ⟨i,(hL i hi).mpr (PSet.subset_iff.mpr ?_),fi⟩
    intro w hw
    obtain ⟨p,hp,e|e⟩ := fi.1 _ hw
    · exact (hD _).mpr ⟨_,hx,_,hp,e⟩
    · exact (hD _).mpr ⟨_,hy,_,hp,e⟩
  obtain ⟨A,ha,hA⟩ := d.product ht ht
  let F (s z : Obj.{u}) := ∃ x ∈ T, ∃ y ∈ T, s.Equiv (pairSet x y) ∧ PK L C x y z
  have fm : Formula V (fun t : Obj.{u} × Obj.{u} => F t.1 t.2) := by
    unfold F PK Double
    ground_formula
  have total (s) (hs : s ∈ A) : ∃ z ∈ V, F s z ∧ ∀ w ∈ V, F s w → z.Equiv w := by
    obtain ⟨x,hx,y,hy,es⟩ := (hA _).mp hs
    obtain ⟨i,hi,fi⟩ := get _ hx _ hx
    obtain ⟨j,hj,fj⟩ := get _ hx _ hy
    obtain ⟨z,hz,fz⟩ := Double.exists d hc (d.trans hl hi) (d.trans hl hj)
    have pk : PK L C x y z := ⟨i,hi,j,hj,fi,fj,fz⟩
    refine ⟨_,hz,⟨_,hx,_,hy,es,pk⟩,?_⟩
    rintro w _ ⟨_,_,_,_,ew,pk'⟩
    obtain ⟨ex,ey⟩ := groundPair_inj (es.symm.trans ew)
    exact pk.congr pk' ex ey
  obtain ⟨N,hn,hN⟩ := d.replace ha _ fm total
  refine ⟨L,hl,N,hn,fun x hx y hy => ?_⟩
  have hs := (hA _).mpr ⟨_,hx,_,hy,.refl _⟩
  obtain ⟨i,hi,fi⟩ := get _ hx _ hx
  obtain ⟨j,hj,fj⟩ := get _ hx _ hy
  obtain ⟨z,hz,fz⟩ := Double.exists d hc (d.trans hl hi) (d.trans hl hj)
  have pk : PK L C x y z := ⟨i,hi,j,hj,fi,fj,fz⟩
  exact ⟨z,(hN _ hz).mpr ⟨_,hs,_,hx,_,hy,.refl _,pk⟩,pk⟩

end IU1794.Extension.Internal.Ordinary.Total
end
