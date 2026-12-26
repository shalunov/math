import IU641Sets
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def coord (M : Model.{u}) (H x : M.obj) (j : N M) := read M (read M H x) j.v

def projAt (M : Model.{u}) (H T : M.obj) (j : N M) :=
  pick M.empty fun U => ∀ q, M.mem q U ↔ ∃ x, M.mem x T ∧ q = coord M H x j

theorem proj_mem (M : Model.{u}) (H T : M.obj) (j : N M) (q : M.obj) :
    M.mem q (projAt M H T j) ↔ ∃ x, M.mem x T ∧ q = coord M H x j := by
  apply pick_set
  exact replace T (((V.const H).rd (V.root M)).rd (V.const j.v))

theorem projV {H T : Γ → M.obj} {j : Γ → N M}
    (hh : V A H) (ht : V A T) (hj : Num A j) :
    V A (fun a => projAt M (H a) (T a) (j a)) := by
  unfold projAt coord
  apply V.pick (V.const _)
  fo

def Hit (M : Model.{u}) (H T : M.obj) (j : N M) :=
  Three M (Q M) (projAt M H T j)

def choice3 (M : Model.{u}) (H J G T : M.obj) :=
  pick (cls3 M (constant M M.empty)) fun y =>
    ∃ j : N M, IsFirst (Hit M H T) j ∧ y = read M G (read M J (projAt M H T j))

theorem choice3V (M : Model.{u}) (H J G : M.obj) : V (base M) (choice3 M H J G) := by
  unfold choice3
  apply V.pick (V.const _)
  unfold IsFirst Hit
  repeat' first | with_reducible apply threeD | with_reducible apply projV | fo1

theorem choice3_good {J G : M.obj} (hj : GraphOn M J (triples M (Q M)) (Q M))
    (hg : OntoGraph M G (Q M) (X3 M)) (H T : M.obj) :
    M.mem (choice3 M H J G T) (X3 M) := by
  unfold choice3
  generalize e : pick _ _ = t
  rcases (pick_iff _ _ _).mp e.symm with ⟨⟨j,h,rfl⟩,_⟩|⟨rfl,_⟩
  · exact (onto_read hg).1 _ (hj.2 _ ((triples_spec M _ _).mpr h.1))
  · exact basePoint M

theorem choice3_eq (H J G T : M.obj) {j : N M} (h : IsFirst (Hit M H T) j) :
    choice3 M H J G T = read M G (read M J (projAt M H T j)) := by
  apply pick_spec
  · exact ⟨j,h,rfl⟩
  rintro y ⟨k,hk,rfl⟩
  rw [first_unique hk h]

theorem proj_triple (M : Model.{u}) (H a b c : M.obj) (j : N M) :
    projAt M H (triple M a b c) j =
      triple M (coord M H a j) (coord M H b j) (coord M H c j) := by
  apply M.ext
  intro q
  rw [proj_mem,triple_mem]
  constructor
  · rintro ⟨x,h,rfl⟩
    rcases (triple_mem _ _ _ _ _).mp h with rfl|rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,(triple_mem _ _ _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(triple_mem _ _ _ _ _).mpr (.inr (.inl rfl)),rfl⟩
    · exact ⟨_,(triple_mem _ _ _ _ _).mpr (.inr (.inr rfl)),rfl⟩

theorem no_hit {H T : M.obj} {j : N M}
    (h : ∀ a b, M.mem a T → M.mem b T → coord M H a j = coord M H b j) :
    ¬ Hit M H T j := by
  rintro ⟨a,b,c,_,_,_,hne,_,_,e⟩
  have p : M.mem a (projAt M H T j) := e.symm ▸ (triple_mem _ _ _ _ _).mpr (.inl rfl)
  have q : M.mem b (projAt M H T j) := e.symm ▸ (triple_mem _ _ _ _ _).mpr (.inr (.inl rfl))
  obtain ⟨x,hx,rfl⟩ := (proj_mem _ _ _ _ _).mp p
  obtain ⟨y,hy,rfl⟩ := (proj_mem _ _ _ _ _).mp q
  exact hne (h x y hx hy)

/-- H is fixed before the full subset, as are J, G and the resulting
graph. R can be any equipotent subrange of the indicated coordinate. -/
theorem selector {J G : M.obj} (H : M.obj) (hj : FixedJ M (Q M) J)
    (hg : OntoGraph M G (Q M) (X3 M)) :
    ∃ F, GraphOn M F (triples M (X3 M)) (X3 M) ∧
      (∀ T, Three M (X3 M) T → read M F T = choice3 M H J G T) ∧
      ∀ B D R, ∀ j : N M, M.sub B (X3 M) → M.sub D B → Full M (Q M) R →
        (∀ x y, M.mem x D → M.mem y D → ∀ k, k < j → coord M H x k = coord M H y k) →
        (∀ q, M.mem q R → ∃ x, M.mem x D ∧ coord M H x j = q) → Colors M (X3 M) F B := by
  obtain ⟨F,hf,ef⟩ := make_graph (X:=triples M (X3 M)) (choice3V M H J G)
    (fun t _ => choice3_good hj.1 hg H t)
  refine ⟨F,hf,fun t h => ef t ((triples_spec M _ _).mpr h),?_⟩
  intro B D R j sub ds fr head range y hy
  obtain ⟨q,hq,rfl⟩ := (onto_read hg).2 y hy
  obtain ⟨U,⟨r,s,t,hr,hs,ht,rs,rt,st,rfl⟩,eu⟩ := hj.2 _ fr q hq
  obtain ⟨a,ha,rfl⟩ := range _ hr
  obtain ⟨b,hb,rfl⟩ := range _ hs
  obtain ⟨c,hc,rfl⟩ := range _ ht
  have raw : Three M D (triple M a b c) :=
    ⟨a,b,c,ha,hb,hc,fun e => rs (e ▸ rfl),fun e => rt (e ▸ rfl),fun e => st (e ▸ rfl),rfl⟩
  have first : IsFirst (Hit M H (triple M a b c)) j := by
    constructor
    · unfold Hit
      rw [proj_triple]
      exact ⟨_,_,_,fr.1 _ hr,fr.1 _ hs,fr.1 _ ht,rs,rt,st,rfl⟩
    · exact fun k hk => no_hit fun x z hx hz => head x z (raw.sub _ hx) (raw.sub _ hz) k hk
  refine ⟨_,raw.mono ds,?_⟩
  rw [ef _ ((triples_spec M _ _).mpr ((raw.mono ds).mono sub)),
    choice3_eq H J G _ first,proj_triple,eu]

end IU641.FO
