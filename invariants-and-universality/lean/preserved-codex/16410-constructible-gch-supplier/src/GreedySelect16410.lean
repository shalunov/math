import GreedyGraph16410
/-! Uniform selection at each ordinal. Use the least level at which the
greedy derivations cover the desired set. No extraneous choices enter
the comparisons returned by the search. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

variable {a j : Obj M} {ts : List (Rule M)}

def labels (a : Obj M) := unionL M (pairL M a (omegaL M))

theorem label_iff (a x : Obj M) :
    mem M x (labels a) ↔ mem M x a ∨ mem M x (omegaL M) :=
  join_iff M a.val M.omega x.val

theorem label_ord (o : M.Ordinal a.val) : M.Ordinal (labels a).val := by
  apply union_ord
  intro x m
  rcases (M.laws.pair_spec _ _ _).mp m with rfl|rfl
  · exact o
  exact M.omega_ord

theorem search_exists (ts : List (Rule M)) (o : M.Ordinal a.val)
    (h : ∃ B, InL M B ∧ M.sub (labels a).val B ∧ ∀ U A : Obj M,
      M.sub B U.val → Covers M ts U (labels a) A → M.sub (L M a.val) A.val) :
    ∃ j r, Search M ts a j r := by
  obtain ⟨V,v,m,k⟩ := h
  obtain ⟨i,b,l⟩ := inL_bound (A := V) fun _ e => inL_down v e
  let U : Obj M := ⟨_,inL_level b⟩
  obtain ⟨T,d⟩ := exact_table U ts
  obtain ⟨A,r,u⟩ := union_exists U (labels a) T
  have wi : M.sub M.omega (labels a).val :=
    fun _ e => (join_iff _ a.val _ _).mpr (.inr e)
  have c := u.covers d (label_ord o) (fun _ e => l _ (m _ e)) wi
  exact ⟨⟨i,inL_ordinal b⟩,r,U,labels a,T,A,⟨_,inL_level o⟩,omegaL M,
    ⟨b,rfl⟩,⟨o,rfl⟩,rfl,label_iff a,d,u,fun _ e => k U A l c _ e⟩

theorem Search.spec (h : Search M ts a j r) :
    ∃ U T A, U.val=L M j.val ∧ ExactTable M ts U T ∧ AllRuns M U (labels a) T A r ∧
      M.Ordinal j.val ∧ IWOrder M (L M a.val) r.val := by
  obtain ⟨U,I,T,A,V,w,⟨oj,e⟩,⟨oa,b⟩,g,q,t,l,f⟩ := h
  have hw : w=omegaL M := Subtype.ext g
  subst w
  have eq : I=labels a := obj_ext _ _ fun i => (q i).trans (label_iff _ _).symm
  subst I
  refine ⟨U,T,A,e,t,l,oj,?_⟩
  rw [←b]
  exact ((l.wo (label_ord oa) t.functional).restrict f).out

theorem Search.same (p : Search M ts a j r) (q : Search M ts a j s) (x y : Obj M) :
    hit M r x y ↔ hit M s x y := by
  obtain ⟨U,T,A,m,g,u,_⟩ := p.spec
  obtain ⟨V,W,B,n,h,v,_⟩ := q.spec
  have e : U=V := Subtype.ext (m.trans n.symm)
  subst V
  have f : T=W := obj_ext _ _ fun i => (g i).trans (h i).symm
  subst W
  exact (u.2 _ _).trans (v.2 _ _).symm

def Local (M : ZFCModel.{0}) (ts : List (Rule M)) (a x y : Obj M) :=
  ∃ j r, Search M ts a j r ∧ hit M r x y ∧ ∀ k, mem M k j → ∀ s, ¬Search M ts a k s

theorem local_test (lit : Literal M) (ts : List (Rule M)) (a x y : Nat) :
    Test M (fun s => Local M ts (s a) (s x) (s y)) := by
  unfold Local
  repeat first | apply test_search lit | apply Test.atom | apply Test.atp | apply Test.both | apply Test.neg | apply Test.imp | apply Test.every | apply Test.some

theorem local_order (lit : Literal M) (h : ∃ j r, Search M ts a j r) :
    ∃ r : Obj M, IWOrder M (L M a.val) r.val ∧
      ∀ x y : Obj M, hit M r x y ↔ Local M ts a x y := by
  obtain ⟨k,s,u⟩ := h
  have ok := u.spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have t : Test M (fun v => ∃ r, Search M ts (v 1) (v 0) r) := by
    apply Test.some; apply test_search lit
  obtain ⟨p,e⟩ := t
  have b : M.Ordinal (sucL M k).val := successor_ord ok
  obtain ⟨j,m,o,⟨r,l⟩,q⟩ := least_label b (fun i => ∃ r, Search M ts a i r)
    p (fun _ => a) (fun _ => e _) ⟨k,(M.mem_succ _ _).mpr (.inr rfl),s,u⟩
  have least (d) (n : mem M d j) (v) (w : Search M ts a d v) : False :=
    q d (b.1 _ m _ n) ⟨v,w⟩ n
  refine ⟨r,l.spec.choose_spec.choose_spec.choose_spec.2.2.2.2,fun x y =>
    ⟨fun u => ⟨j,r,l,u,least⟩,?_⟩⟩
  rintro ⟨d,v,w,h,g⟩
  rcases obj_compare (x := j) (y := d) o w.spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    with rfl|z|z
  · exact (w.same l x y).mp h
  · exact (g _ z r l).elim
  exact (least d z v w).elim

end IU16410.Construct.GreedyOrder
