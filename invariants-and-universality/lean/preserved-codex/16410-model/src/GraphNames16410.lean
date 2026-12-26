import CohenParameters16410

/-! For each extension function on two old sets, a condition in the
actual filter rules out all collisions in its ground relation name. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.GenericPair
open ZFCModel
universe u
variable (E : GenericPair.{u})

def active (M : ZFCModel.{u}) (P a p x y : M.obj) :=
  ∃ z t, z = M.ordered x y ∧ M.mem t P ∧ M.atPair a z t ∧ M.sub t p

theorem Dactive (M : ZFCModel.{u}) (p a q x y : Nat) :
    M.D (fun s => active M (s p) (s a) (s q) (s x) (s y)) := by
  unfold active
  sets16410

theorem promote {M : ZFCModel.{u}} {P a p q x y : M.obj} (v : M.sub p q)
    (h : active M P a p x y) : active M P a q x y := by
  obtain ⟨z,t,e,u,b,s⟩ := h
  exact ⟨z,t,e,u,b,fun i hi => v _ (s _ hi)⟩

def clash (M : ZFCModel.{u}) (P a A B p : M.obj) :=
  ∃ x y z, M.mem x A ∧ M.mem y B ∧ M.mem z B ∧ ¬y = z ∧
    active M P a p x y ∧ active M P a p x z

theorem Dclash (M : ZFCModel.{u}) (p a x y q : Nat) :
    M.D (fun s => clash M (s p) (s a) (s x) (s y) (s q)) := by
  unfold clash
  repeat first | apply Dactive | apply D.atom | apply D.equal | apply D.neg | apply D.both |
                 apply D.some

theorem graph_name (raw : E.relationNames) {A B : E.ground.obj} {f : E.extension.obj}
    (hf : E.extension.Map f (E.includeGround A) (E.includeGround B)) :
    ∃ P a p, (∀ q, E.ground.mem q P ↔ E.ground.AddCondition q) ∧ E.ground.mem p P ∧
      (∀ q, E.ground.mem q P → E.ground.sub p q → ¬clash E.ground P a A B q) ∧
      ∀ x y, E.ground.mem x A → E.ground.mem y B →
        E.extension.atPair f (E.includeGround x) (E.includeGround y) →
        ∃ q, E.ground.mem q P ∧ E.ground.sub p q ∧ active E.ground P a q x y := by
  let M := E.ground
  obtain ⟨C,hC⟩ := M.cartesian A B
  have sub : E.extension.sub f (E.includeGround C) := by
    intro t ht
    obtain ⟨x,hx,e⟩ := hf.1 _ ht
    obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
    obtain ⟨v,hv,w⟩ := (E.membership _ _).mp (hf.2 _ ((E.lift_mem _ _).mpr hu)).1
    rw [e,← w,← E.lift_ordered,E.lift_mem]
    exact (hC _).mpr ⟨u,v,hu,hv,rfl⟩
  obtain ⟨a,read⟩ := raw _ _ sub
  obtain ⟨P,hP⟩ := M.poset
  have Gmem (q) (h : E.extension.mem (E.includeGround q) E.generic) : M.mem q P := by
    obtain ⟨u,b,e⟩ := E.conditions _ h
    exact (hP _).mpr ((E.injective _ _ e) ▸ b)
  have val (q x y) (hg : E.extension.mem (E.includeGround q) E.generic)
      (hx : M.mem x A) (hy : M.mem y B) (b : active M P a q x y) :
      E.extension.app f (E.includeGround x) = E.includeGround y := by
    obtain ⟨_,t,rfl,m,p,u⟩ := b
    apply map_at hf
    unfold Sets.atPair
    rw [← E.lift_ordered]
    exact (read _ ((hC _).mpr ⟨x,y,hx,hy,rfl⟩)).mpr
      ⟨t,(hP _).mp m,E.weaker _ _ hg ((hP _).mp m) u,p⟩
  obtain ⟨d,hd⟩ := M.cut P (push P (push a (push A (M.env B))))
    (fun s => clash M (s 1) (s 2) (s 3) (s 4) (s 0) ∨
      ¬∃ q, M.mem q (s 1) ∧ M.sub (s 0) q ∧ clash M (s 1) (s 2) (s 3) (s 4) q)
    (by repeat first | apply Dclash | apply D.sub | apply D.atom | apply D.both |
                       apply D.either | apply D.neg | apply D.some)
  change ∀ p, M.mem p d ↔ M.mem p P ∧ (clash M P a A B p ∨
    ¬∃ q, M.mem q P ∧ M.sub p q ∧ clash M P a A B q) at hd
  have dense : M.Dense d := by
    refine ⟨fun _ h => (hP _).mp ((hd _).mp h).1,?_⟩
    intro p hp
    by_cases e : ∃ q, M.mem q P ∧ M.sub p q ∧ clash M P a A B q
    · obtain ⟨q,t,r,c⟩ := e
      exact ⟨q,(hd _).mpr ⟨t,.inl c⟩,r⟩
    · exact ⟨p,(hd _).mpr ⟨(hP _).mpr hp,.inr e⟩,fun _ h => h⟩
  obtain ⟨p,hp,gp⟩ := E.meets _ dense
  rcases ((hd _).mp hp).2 with ⟨x,y,z,hx,hy,hz,ne,u,v⟩|no
  · exact (ne (E.injective _ _ ((val _ _ _ gp hx hy u).symm.trans (val _ _ _ gp hx hz v)))).elim
  refine ⟨P,a,p,hP,Gmem _ gp,fun q h s b => no ⟨q,h,s,b⟩,?_⟩
  intro x y hx hy e
  unfold Sets.atPair at e
  rw [← E.lift_ordered] at e
  obtain ⟨t,ht,gt,b⟩ := (read _ ((hC _).mpr ⟨x,y,hx,hy,rfl⟩)).mp e
  obtain ⟨q,gq,u,v⟩ := E.directed _ _ gp gt
  exact ⟨q,Gmem _ gq,u,_,_,rfl,(hP _).mpr ht,b,v⟩

end IU16410.GenericPair
