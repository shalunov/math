import Couple824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
open IU16410
namespace Brief824.Principal
open Indexed UnionCode Table Run
universe u
variable {M : Sets.{u}} (h : ZF M) {W b c y x : M.obj}

def routed (a : O M) (R : Wire M) (i j : O M) :=
  ∃ k, j = pair h a k ∧ (compose M R (fun u v => snd h v u) i k ∧
    compose M (snd h) (fun u v => fst h v u) i k)

theorem route {R : Wire M} (r : RelIn M R) (a : O M) : RelIn M (routed h a R) :=
  Indexed.flip h (tag h a (Indexed.flip h (both_rel h
    (compose_in h r (Indexed.flip h (snd_in h)))
    (compose_in h (snd_in h) (Indexed.flip h (fst_in h))))))

theorem routing (a : O M) (R : Wire M) (i n : O M) (P : O M → Prop) :
    (∃ j, routed h a R (pair h i n) j ∧ P j) ↔
    ∃ w, R (pair h i n) w ∧ P (pair h a (pair h n w)) := by
  constructor
  · rintro ⟨_,⟨k,rfl,⟨w,e,f⟩,l,g,u⟩,v⟩
    obtain ⟨s,t,rfl⟩ := decompose h k
    rw [(snd_eq h ..).mp g] at u
    obtain rfl := (fst_eq h ..).mp u
    obtain rfl := (snd_eq h ..).mp f
    exact ⟨_,e,v⟩
  · rintro ⟨w,e,v⟩
    exact ⟨_,⟨_,rfl,⟨w,e,⟨_,rfl⟩⟩,n,⟨_,rfl⟩,⟨_,rfl⟩⟩,v⟩

def matchesAt (W b x : M.obj) (i n : O M) :=
  ∃ w, request M W b (pair h i n) w ∧ Word.cylinder h x w

theorem matches_code {f : M.obj} (mf : Word.allBasic h f) (W : M.obj)
    (rb : real M b) (rc : real M c) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y → ∀ i n,
      (eval M q x y (pair h i n).val ↔
        (matchesAt h W b (M.app f x) i n ∧ ¬ onBit M y n) ∨
        (matchesAt h W c (M.app f x) i n ∧ onBit M y n)) := by
  obtain ⟨p,cp,v⟩ := couples h mf
  obtain ⟨q,cq,e⟩ := Word.anyOf h cp (Indexed.union h
    (route h (requests h W rb) (zero h)) (route h (requests h W rc) (one h)))
  refine ⟨q,cq,?_⟩
  intro x y rx ry i n
  rw [e _ _ rx ry]
  have s : ∀ A B C : O M → Prop, (∃ j, (A j ∨ B j) ∧ C j) ↔
      (∃ j, A j ∧ C j) ∨ (∃ j, B j ∧ C j) := by
    intro A B C
    constructor
    · rintro ⟨j,(a|b'),c'⟩
      · exact .inl ⟨j,a,c'⟩
      · exact .inr ⟨j,b',c'⟩
    · rintro (⟨j,a,c'⟩|⟨j,b',c'⟩)
      · exact ⟨j,.inl a,c'⟩
      · exact ⟨j,.inr b',c'⟩
  rw [s,routing,routing]
  apply or_congr
  · constructor
    · rintro ⟨w,r,u⟩
      obtain ⟨g,k⟩ := (v _ _ rx ry n w).1.mp u
      exact ⟨⟨w,r,g⟩,k⟩
    · rintro ⟨⟨w,r,g⟩,k⟩
      exact ⟨w,r,(v _ _ rx ry n w).1.mpr ⟨g,k⟩⟩
  · constructor
    · rintro ⟨w,r,u⟩
      obtain ⟨g,k⟩ := (v _ _ rx ry n w).2.mp u
      exact ⟨⟨w,r,g⟩,k⟩
    · rintro ⟨⟨w,r,g⟩,k⟩
      exact ⟨w,r,(v _ _ rx ry n w).2.mpr ⟨g,k⟩⟩

def dictionary (M : Sets.{u}) (W : M.obj) :=
  ∀ v j, nat M v → nat M j → (M.atPair W v j ↔ Word.marked M v j)
include h in
theorem working (d : dictionary M W) : Approx.works M W := by
  refine ⟨⟨_,h.zero_nat,fun j nj a =>
    Word.mark0 h j ((d _ _ h.zero_nat nj).mp a)⟩,?_⟩
  intro i k ni nk
  obtain ⟨m,t⟩ := Address.index_total h ni nk
  refine ⟨_,h.succ_nat t.2.2.1,fun j nj => ?_⟩
  rw [d _ _ (h.succ_nat t.2.2.1) nj,Word.cons h t,d _ _ nk nj]

theorem cylinder (d : dictionary M W) (x : M.obj) (w : O M) :
    Word.cylinder h x w ↔ ∃ n v, idx M n v w.val ∧ pattern M W n v x := by
  obtain ⟨n,v,rfl⟩ := decompose h w
  rw [Word.cylinder_spec]
  constructor
  · intro e
    exact ⟨_,_,Indexed.index h n v,fun i ni =>
      (d _ _ v.property (h.lt_nat n.property ni)).trans (e i ni).symm⟩
  · rintro ⟨m,k,t,e⟩
    obtain ⟨rfl,rfl⟩ := Address.unique h t (Indexed.index h n v)
    exact fun i ni => (e _ ni).symm.trans (d _ _ v.property (h.lt_nat n.property ni))

theorem matches_iff (d : dictionary M W) (rx : real M x) (i n : O M) (b : M.obj) :
    matchesAt h W b x i n ↔ ∃ q : Program M, named W i.val q ∧ run q b x n.val := by
  constructor
  · rintro ⟨w,⟨j,k,t,q,e,a⟩,z⟩
    obtain ⟨l,u⟩ := Address.unique h t (Indexed.index h i n)
    have ji : j = i := Subtype.ext l
    have kn : k = n := Subtype.ext u
    subst j k
    exact ⟨q,e,(local_iff h (good e) rx (working h d) n).mpr ⟨w,a,(cylinder h d x w).mp z⟩⟩
  · rintro ⟨q,e,a⟩
    obtain ⟨w,b',z⟩ := (local_iff h (good e) rx (working h d) n).mp a
    exact ⟨w,⟨i,n,Indexed.index h i n,q,e,b'⟩,(cylinder h d x w).mpr z⟩
end Brief824.Principal
