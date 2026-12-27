import PermJoinSymmetry
import PermJoinMode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {G₀ Q₀ P₀ T V₀ k : M.obj}

def Ordered (M : Sets.{u}) (C d I a T P : M.obj) :=
  (∀ x, M.mem x T ↔ tuple M C I x) ∧ uf M T P ∧
  ∀ E, M.sub E T → (M.mem E P ↔ AE M C I (fun u => ∃ x, M.mem x E ∧ Draw M C d I a u x))

include z
/-- From the literal singleton-orbit law to the ordered tuple ultrafilter.
The inverse here is unique by triviality of the action. -/
theorem ordered_law (ag : action M C I a G₀)
    (triv : ∀ g, M.mem g G₀ → ∀ i, M.mem i I → M.app g i = i)
    (h : law M C d I a G₀ Q₀ P₀) :
    ∃ T P, Ordered M C d I a T P := by
  let T := M.sUnion Q₀
  let B := Link.carrier z
  have ht (x) : M.mem x T ↔ tuple M C I x := by
    rw [show T = M.sUnion Q₀ from rfl,z.union_spec]
    constructor
    · rintro ⟨_,m,n⟩
      exact orbit_tuple h.1 m n
    · intro xt
      obtain ⟨o,ho⟩ := z.orbit_exists ag xt
      exact ⟨o,(h.1 _).mpr ⟨x,xt,ho⟩,ZF.orbit_self ag xt ho⟩
  have eq (o) (m : M.mem o Q₀) (x) (n : M.mem x o) (y) (k' : M.mem y o) : y = x := by
    obtain ⟨r,rt,v⟩ := (h.1 o).mp m
    have single (t) (s : M.mem t o) : t = r := by
      obtain ⟨tt,g,hg,e⟩ := (v _).mp s
      exact z.mapext tt.1 rt.1 (fun j mj => by rw [e j mj,triv _ hg _ mj])
    exact (single _ k').trans (single _ n).symm
  obtain ⟨f,hf,p⟩ := unique_graph z (X:=Q₀) (Y:=T) (R:=fun o x => M.mem x o)
    ((V.last _).mem (V.root B).up) (by
      intro o m
      obtain ⟨x,n⟩ := has_rep ag h.1 m
      exact ⟨x,(ht _).mpr (orbit_tuple h.1 m n),n⟩)
    (fun o m x _ n y _ k' => eq o m x n y k')
  obtain ⟨P,w⟩ := z.image_exists hf P₀
  refine ⟨T,P,ht,z.image_uf h.2.1 hf w,?_⟩
  intro E se
  obtain ⟨D₀,ds,r⟩ := z.preimage hf E
  rw [w,and_iff_right se]
  refine (z.large_iff h.2.1 ds _ r).symm.trans (((ZF.law_iff.mp h).2.2 _ ds).trans ?_)
  constructor
  · intro a'
    apply ZF.ae_mono a'
    rintro u _ ⟨o,m,x,n,draw⟩
    have v := ds _ m
    have b' := (r _ v).mp m
    rw [eq _ v _ n _ (p _ v)] at b'
    exact ⟨x,b',orbit_tuple h.1 v n,draw⟩
  · intro a'
    apply ZF.ae_mono a'
    rintro u _ ⟨x,n,xt,draw⟩
    obtain ⟨o,ho⟩ := z.orbit_exists ag xt
    have m := (h.1 o).mpr ⟨x,xt,ho⟩
    have v := ZF.orbit_self ag xt ho
    exact ⟨o,(r _ m).mpr (by rw [eq _ m _ v _ (p _ m)]; exact n),x,v,draw⟩

theorem ordered_projection (hi : KF M I) (ag : action M C I a G)
    (hq : Quotient M C I G Q) (t : ∀ x, M.mem x T ↔ tuple M C I x) :
    ∃ k, M.Map k T Q ∧ ∀ x, M.mem x T → M.mem x (M.app k x) := by
  let B := Link.carrier z
  refine unique_graph z (X:=T) (Y:=Q) (R:=fun x o => M.mem x o)
    ((V.root B).up.mem (V.last _)) ?_ ?_
  · intro x m
    have xt := (t x).mp m
    obtain ⟨o,v⟩ := z.orbit_exists ag xt
    exact ⟨o,(hq _).mpr ⟨x,xt,v⟩,ZF.orbit_self ag xt v⟩
  · intro x _ o m u o' n v
    have e := centered z hi ag hq m u
    have e' := centered z hi ag hq n v
    exact z.ext _ _ fun y => (e' y).trans (e y).symm

theorem ordered_shift (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (hi : KF M I) (ag : action M C I a G)
    (hg : M.mem g G) (ord : Ordered M C d I a T P)
    {A : M.obj → Prop} (h : Large M T P A) :
    ∃ x y, M.mem x T ∧ M.mem y T ∧ A x ∧ A y ∧ Reindex M I g x y := by
  obtain ⟨E,m,t⟩ := h
  have e := (ord.2.2 E (z.powerset_uf ord.2.1 m)).mp m
  obtain ⟨Z,hz⟩ := z.maps_exists I (M.power C)
  obtain ⟨f,hf,_,p⟩ := row_shift z (ag.2.2 _ hg).1 (ag.2.2 _ hg).2.2.1 hz
  have sz : M.sub T Z := fun _ n => (hz _).mpr ((ord.1 _).mp n).1
  obtain ⟨k,hk,w⟩ := z.restrict hf sz (D:=T) (by
    intro x u
    have xt := (ord.1 _).mp u
    refine (ord.1 _).mpr ⟨(hz _).mp (hf.2 _ (sz _ u)).1,?_⟩
    intro i n
    rw [p _ (sz _ u) i n]
    exact xt.2 _ ((ag.2.2 _ hg).1.2 _ n).1)
  obtain ⟨D₀,ds,r⟩ := z.preimage hk E
  have mem : M.mem D₀ P := by
    apply (ord.2.2 D₀ ds).mpr
    refine reindex_ae z hc hi ag hg e ?_
    rintro u v um vm q ⟨y,ym,yd⟩
    obtain ⟨g',m',inv,rev⟩ := z.action_inverse hi ag hg
    have i' : Reindex M I g' v u := by
      intro i n
      rw [q _ ((ag.2.2 _ m').1.2 _ n).1,rev _ n]
    obtain ⟨x,xd,k'⟩ := shift_draw z hc dd ml ag m' vm i' yd
    have a' := (ord.1 _).mpr xd.1
    have eq : M.app k x = y := by
      rw [w x a']
      apply z.mapext ((hz _).mp (hf.2 _ (sz _ a')).1) yd.1.1
      intro i n
      rw [p _ (sz _ a') i n,k' _ ((ag.2.2 _ hg).1.2 _ n).1]
      rw [inv _ n]
    exact ⟨x,(r _ a').mpr (eq.symm ▸ ym),xd⟩
  obtain ⟨x,n,a',b'⟩ := z.large_point ord.2.1
    (ZF.large_and ord.2.1 (show Large M T P A from ⟨E,m,t⟩)
      (show Large M T P (fun x => M.mem (M.app k x) E) from ⟨D₀,mem,r⟩))
  refine ⟨x,_,n,(hk.2 _ n).1,a',(t _ (hk.2 _ n).1).mp b',?_⟩
  rw [w _ n]
  exact p x (sz _ n)
end IU874.PermJoin
