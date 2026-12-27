import Scale824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def chain (M : Sets.{u}) (p : M.obj) (f : Formula) (a G : M.obj) :=
  ∀ i x, M.atPair G i x → (i = M.empty ∧ x = a) ∨
    ∃ j y, nat M j ∧ i = M.succ j ∧ M.atPair G j y ∧ least M (scale M p f) y x

def reaches (M : Sets.{u}) (p : M.obj) (f : Formula) (a i x : M.obj) :=
  ∃ G, chain M p f a G ∧ M.atPair G i x

def chainF (f : Formula) (w z p a G : Nat) := Formula.all (.all (.imp (cell (G+2) 1 0)
  (either (both (.eq 1 (z+2)) (.eq 0 (a+2))) (someQ (someQ (both (.mem 1 (w+4))
    (both (Path.F.inc 1 3) (both (cell (G+4) 1 0)
      (firstF (scaleF f) (w+4) (z+4) (p+4) 0 2)))))))))
def reachesF (f : Formula) (w z p a i x : Nat) := someQ (both (chainF f (w+1) (z+1) (p+1) (a+1) 0)
  (cell 0 (i+1) (x+1)))

include h
theorem chain_ok (f : Formula) (v : Nat → M.obj) (w z p a G : Nat)
    (u : v w = M.omega) (d : v z = M.empty) :
    (chainF f w z p a G).holds M.mem v ↔ chain M (v p) f (v a) (v G) := by
  have e := fun i x j y => first_ok (scale_ok h (v p) f) (push y (push j (push x (push i v))))
    (w+4) (z+4) (p+4) 0 2 u d rfl
  simp only [chainF,all_ok,imp_ok,cell_ok _ h,either_ok,both_ok,eq_ok,some_ok,mem_ok,
    Path.F.inc_ok h _,e,push,u,d,chain,nat]

theorem reaches_ok (f : Formula) (v : Nat → M.obj) (w z p a i x : Nat)
    (u : v w = M.omega) (d : v z = M.empty) :
    (reachesF f w z p a i x).holds M.mem v ↔ reaches M (v p) f (v a) (v i) (v x) := by
  have e := fun G => chain_ok h f (push G v) (w+1) (z+1) (p+1) (a+1) 0 u d
  simp only [reachesF,some_ok,both_ok,e,cell_ok _ h,push,reaches]

variable {p a i x y : M.obj} {f : Formula}
theorem start : reaches M p f a M.empty x ↔ x = a := by
  constructor
  · rintro ⟨G,k,t⟩
    rcases k _ _ t with ⟨_,e⟩|⟨j,_,_,e,_⟩
    · exact e
    · exact False.elim (h.empty_spec j (e.symm ▸ (h.succ_iff ..).mpr (.inl rfl)))
  · rintro rfl
    obtain ⟨G,e⟩ := Rank.adj h M.empty M.empty x
    refine ⟨G,?_,(e ..).mpr (.inr ⟨rfl,rfl⟩)⟩
    intro i t z
    exact .inl (((e ..).mp z).resolve_left (h.empty_spec _))

theorem advance (ni : nat M i) :
    reaches M p f a (M.succ i) x ↔ ∃ y, reaches M p f a i y ∧ least M (scale M p f) y x := by
  constructor
  · rintro ⟨G,k,t⟩
    rcases k _ _ t with ⟨e,_⟩|⟨j,y,nj,e,r,v⟩
    · exact False.elim (h.empty_spec i (e ▸ (h.succ_iff ..).mpr (.inl rfl)))
    · obtain rfl := Path.succ_inj h ni nj e
      exact ⟨y,⟨_,k,r⟩,v⟩
  · rintro ⟨y,⟨G,k,u⟩,v⟩
    obtain ⟨H,e⟩ := Rank.adj h G (M.succ i) x
    refine ⟨H,?_,(e ..).mpr (.inr ⟨rfl,rfl⟩)⟩
    intro j z t
    rcases (e ..).mp t with m|⟨rfl,rfl⟩
    · rcases k _ _ m with b|⟨l,d,g,o,s,y⟩
      · exact .inl b
      · exact .inr ⟨l,d,g,o,(e ..).mpr (.inl s),y⟩
    · exact .inr ⟨i,y,ni,rfl,(e ..).mpr (.inl u),v⟩

theorem iteration (p : M.obj) (f : Formula) (o : M.Ordinal a) :
    ∀ i, nat M i → ∃ x, reaches M p f a i x ∧ M.Ordinal x ∧
      ∀ y, reaches M p f a i y → y = x := by
  let q := someQ (both (reachesF f 2 3 4 5 1 0) (both (Rank.F.ordinal 0)
    (.all (.imp (reachesF f 3 4 5 6 2 0) (.eq 0 1)))))
  let s := push M.omega (push M.empty (push p fun _ => a))
  refine h.omega_induction (fun i => ∃ x, reaches M p f a i x ∧ M.Ordinal x ∧
    ∀ y, reaches M p f a i y → y = x) q s ?_ ?_ ?_
  · intro i
    have r := fun x => reaches_ok h f (push x (push i s)) 2 3 4 5 1 0 rfl rfl
    have t := fun x y => reaches_ok h f (push y (push x (push i s))) 3 4 5 6 2 0 rfl rfl
    simp only [q,some_ok,both_ok,r,Rank.F.ordinal_ok _,all_ok,imp_ok,t,eq_ok,push,s]
  · exact ⟨a,(start h).mpr rfl,o,fun _ => (start h).mp⟩
  · rintro j nj ⟨b,g,r,e⟩
    obtain ⟨v,z⟩ := scale_total h p f r
    refine ⟨v,(advance h nj).mpr ⟨_,g,z⟩,z.1,?_⟩
    intro y t
    obtain ⟨l,k,u⟩ := (advance h nj).mp t
    obtain rfl := e l k
    exact least_unique h u z
end Brief824.Relative
