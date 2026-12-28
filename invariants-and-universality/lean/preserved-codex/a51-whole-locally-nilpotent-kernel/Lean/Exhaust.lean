module

public import Palette

/-!
Feed the ordered palette and ambient barrier into the existing two-scale
construction. The engine induction and packing specialization adapt
BorelProof.Clusters. The other steps use its checked definitions and
theorems directly, including Cluster.fuse, flat_cover, with_pin_chart
and hyperfinite_of_domain_covers.
-/

@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

universe u
variable {G : Type u} {X Q : Type*} [Group G] [Group Q] [MulAction G X]
  {K : Subgroup G} [K.Normal] {Y : Set X} {c : Chart K Y Q} {S : Set G} {P : Set Q}
  [MeasurableSpace X] [Countable G] [StandardBorelSpace X] {n : ℕ}

namespace Barrier
variable (bar : Barrier c)
include bar

theorem separate [Countable Q] (ha : BorelAction G X) (my : MeasurableSet Y) (hp : P.Finite) :
    ∃ n : ℕ, ∀ E : Set G, E.Finite →
      ∃ f : X → Fin n, Fibers f ∧ SepProj c univ E P f := by
  induction P, hp using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,fun E _ => ⟨fun _ => 0,fun _ => borel_const _,?_⟩⟩
    rintro _ _ _ _ _ _ ⟨_,_,u,_⟩
    exact u.elim
  | @insert p P _ _ ih =>
    obtain ⟨a,w⟩ := ih
    by_cases one : p = 1
    · subst p
      refine ⟨a,?_⟩
      intro E he
      obtain ⟨f,m,h⟩ := w _ he
      refine ⟨f,m,?_⟩
      rintro x hx y hy s e ⟨g,hg,u|u,v⟩
      · exact ⟨g,hg,mem_one.mpr u,v⟩
      exact h x hx y hy s e ⟨g,hg,u,v⟩
    refine ⟨154240*a,?_⟩
    intro E he
    obtain ⟨f,mf,sf⟩ := w _ he
    obtain ⟨F,_,fk,b⟩ := c.planned (BoundedBy.of_fin he)
    obtain ⟨M,hm,sm,ok⟩ := b E he Subset.rfl
    have r := request (c.sect p).1 (by rwa [(c.sect p).2]) hm.fin
      (show M ⊆ (K : Set G) from fun _ h => (Subgroup.closure_le K).mpr fk (sm h))
    obtain ⟨g,mg,sg⟩ := r.palette ha my (home c) bar
    refine ⟨_,((show Fibers g from mg).pair mf).map finProdFinEquiv,?_⟩
    rintro x hx y hy h e ⟨u,hu,t,eu⟩
    obtain ⟨eg,ef⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
    rcases t with t | t
    · have v := letter (c.rep p) (ok _ hx.1 _ hy.1 h p ⟨u,hu,t,eu⟩)
      rw [smul_inv_smul] at v
      exact (sg _ hx.1 _ hy.1 v eg).elim
    exact sf x hx y hy h ef ⟨u,hu,t,eu⟩

theorem horizontal (ha : BorelAction G X) (my : MeasurableSet Y) (hs : BoundedBy K S) :
    ∃ V q, BoundedBy K V ∧ V ⊆ (K : Set G) ∧
      ∀ E : Set G, E.Finite → E ⊆ S → ∀ T : Set G, Test T →
        ∃ A : Set X, Good T q A ∧ ∃ D : Set G, Test D ∧ D ⊆ V ∧
          ∃ R : X → X → Prop, Cells (Orbit G) R ∧ Visible D R ∧
            (∀ x ∈ Y ∩ A, R x x) ∧
            ∀ x ∈ Y ∩ A, ∀ y ∈ Y ∩ A, Step E x y → Proj c 1 x y → R x y := by
  obtain ⟨F,hf,fk,w⟩ := c.planned hs
  obtain ⟨q,b⟩ := bar F hf fk
  refine ⟨(Subgroup.closure F : Set G),q,
    BoundedBy.closure hf fk,fun _ h => (Subgroup.closure_le K).mpr fk h,?_⟩
  intro E he sub T ht
  obtain ⟨M,hm,sm,ok⟩ := w E he sub
  obtain ⟨Z,gz,d,a⟩ := b M hm sm Y my (home c) T ht
  refine ⟨_,gz,M^d,hm.pow d,sub_pow sm d,_,a.cells ha hm (my.inter gz.meas),
    a.visible hm,fun _ hx => Reach.refl hx,?_⟩
  intro x hx y hy e p
  have s := ok x hx.1 y hy.1 e 1 p
  rw [c.r1,inv_one,one_smul] at s
  exact Reach.tail (Reach.refl hx) s hy

theorem engine (ha : BorelAction G X) (my : MeasurableSet Y)
    (hp : Test P) (hs : BoundedBy K S) (n : ℕ) : Engine c P n S := by
  induction n generalizing S with
  | zero => exact c.base _ _
  | succ n ih =>
    obtain ⟨D,q,bd,sk,h⟩ := bar.horizontal ha my hs
    obtain ⟨E,U,r,be,bu,go⟩ := ih (hs.ramp bd)
    refine ⟨S ∪ E,spread S D U,q+r,hs.union be,hs.spread bd bu,?_⟩
    intro V hv sub T ht
    obtain ⟨Z,gz,W,hw,sw,R',hr,vis,refl,low⟩ := h V hv.fin sub T ht
    obtain ⟨L,I,hl,sl,hi,si,Z',gz',fuse⟩ := go _ (ramp_test hv hw) (ramp_mono sub sw) T ht
    refine ⟨V ∪ L,spread V W I,hv.union hl,union_subset_union sub sl,spread_test hv hw hi,
      spread_mono sub sw si,_,gz.inter gz',?_⟩
    intro A sa ma f mf bound sep
    let B := A ∩ {x | f x = n}
    let C := A \ B
    have mb : MeasurableSet B := ma.inter (mf n)
    have mc : MeasurableSet C := ma.diff mb
    have d : Disjoint B C := Set.disjoint_left.mpr (fun _ h k => k.2 h)
    have small (x : X) (hx : x ∈ C) : f x < n := by
      have l := bound x hx.1
      have neq : f x ≠ n := fun e => hx.2 ⟨hx.1,e⟩
      omega
    obtain ⟨u,old⟩ := fuse C (fun _ h => ⟨(sa h.1).1,(sa h.1).2.2⟩) mc f mf small
      (fun x hx y hy e => sep x hx.1 y hy.1 (e.mono subset_union_right))
    have good (x : X) (hx : x ∈ B) (y : X) (hy : y ∈ B) (e : Step V x y)
        (p : Proj c (P*P) x y) : R' x y :=
      low x ⟨(sa hx.1).1,(sa hx.1).2.1⟩ y ⟨(sa hy.1).1,(sa hy.1).2.1⟩ e
        (sep x hx.1 y hy.1 (e.mono subset_union_left)
          ((show f x = n from hx.2).trans (show f y = n from hy.2).symm) p)
    have eq : B ∪ C = A := by
      apply Subset.antisymm (union_subset inter_subset_left sdiff_subset)
      intro x hx
      by_cases h : x ∈ B
      · exact .inl h
      exact .inr ⟨hx,h⟩
    rw [← eq]
    exact Cluster.fuse ha mb mc d hr vis hv hw hi hp (sw.trans sk)
      (fun _ h => refl _ ⟨(sa h.1).1,(sa h.1).2.1⟩) good old

variable [Countable Q]

theorem clustering (ha : BorelAction G X)
    (my : MeasurableSet Y) (hp : Test P) (hs : BoundedBy K S) :
    ∃ U q, BoundedBy K U ∧
      ∀ E, Test E → E ⊆ S → ∀ T : Set G, Test T →
        ∃ Z : Set X, Good T q Z ∧ ∃ D, Test D ∧ D ⊆ U ∧
          ∃ f, Cluster c (Y ∩ Z) E D P f := by
  obtain ⟨n,pre⟩ := bar.separate ha my (hp.fin.mul hp.fin)
  obtain ⟨_,U,q,_,bu,run⟩ := bar.engine ha my hp hs n
  refine ⟨U,q,bu,?_⟩
  intro E he sub T ht
  obtain ⟨V,D,hv,_,hd,sd,A,ga,w⟩ := run E he sub T ht
  obtain ⟨h,mh,p⟩ := pre V hv.fin
  refine ⟨_,ga,D,hd,sd,w _ Subset.rfl (my.inter ga.meas)
    _ (mh.map Fin.val) (fun x _ => (h x).isLt) ?_⟩
  intro x hx y hy e u
  exact p x ⟨hx.1,mem_univ _⟩ y ⟨hy.1,mem_univ _⟩ e (Fin.ext u)

theorem solve (ha : BorelAction G X) (my : MeasurableSet Y)
    (pk : Packing (⊤ : Subgroup Q) n) : H (kernelCaps K) (Fin (n+1)) Y := by
  intro A ba
  have bal : BoundedBy K (A^(n+1)) := (show BoundedBy K A from ba).pow _
  have fl := (c.control bal.1).1
  obtain ⟨P,R,hp,hr,ip,sep,pack⟩ := pk _ (toTest fl) (fun _ _ => Subgroup.mem_top _)
  obtain ⟨V,q,bv,w⟩ := bar.clustering ha my hp (bal.mul bal)
  refine ⟨handles V (A^(n+1)),q,handles_bound bv bal,?_⟩
  intro S hs sa T ht
  have ss : S^(n+1) ⊆ A^(n+1) := pow_subset_pow_left sa
  have test : Test ((S^(n+1))*(S^(n+1))) := by rw [← sq]; exact (hs.pow _).pow _
  obtain ⟨Z,gz,U,hu,su,f,h⟩ := w _ test (mul_subset_mul ss ss) T ht
  have inc : c.image (S^(n+1)) ⊆ P :=
    (image_mono (show S^(n+1) ∩ (c.L : Set G) ⊆ A^(n+1) ∩ (c.L : Set G) from fun _ h => ⟨ss h.1,h.2⟩)).trans (subset_close.trans ip)
  refine ⟨_,toTest (hu.fin.mul (hu.fin.mul (hs.pow (n+1)).fin)),handles_mono su ss,
    flat_cover ha my hs hu gz h.meas h.step ?_⟩
  exact fun _ hx => h.count inter_subset_left (hs.pow _) hp hr inc sep pack hx

end Barrier

theorem outer [Group.IsNilpotent (G ⧸ K)] [Group.FG (G ⧸ K)]
    (ha : BorelAction G X)
    (est : ∀ (Q : Type u) [Group Q] [Group.IsNilpotent Q] [Group.FG Q] [Countable Q],
      ∀ Y : Set X, MeasurableSet Y → ∀ c : Chart K Y Q, Barrier c) :
    Hyperfinite (MulAction.orbitRel G X).r := by
  have : Countable (G ⧸ K) := (QuotientGroup.mk_surjective :
    Function.Surjective (QuotientGroup.mk : G → G ⧸ K)).countable
  let π := QuotientGroup.mk' K
  obtain ⟨R,r⟩ := exists_surjective_nat (Finset G)
  let D (i : ℕ) := {x : X | Pin π (R i) x}
  have m (i : ℕ) : MeasurableSet (D i) := pin_measurable ha π _
  refine hyperfinite_of_domain_covers ha D m ?_ ?_
  · intro x
    obtain ⟨A,u⟩ := pin_cover π x
    obtain ⟨i,rfl⟩ := r A
    exact ⟨i,u⟩
  intro i
  refine with_pin_chart (X := X) (π' := π) QuotientGroup.mk_surjective
    (QuotientGroup.ker_mk' K).symm (R i) ?_
  intro Q _ _ _ _ c
  obtain ⟨n,pk⟩ := nil_packing Q
  exact ⟨kernelCaps K,n+1,(est Q _ (m i) c).solve ha (m i) pk⟩

end Weiss.Ordered
