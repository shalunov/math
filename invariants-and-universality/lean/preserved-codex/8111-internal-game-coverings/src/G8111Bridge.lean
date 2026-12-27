import G8111Keys

/-! Strategy conversion at every legal history and exact readback of the original winning predicate. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


variable {σ : Fn M} {W : M.obj}

def Represents (M : Model.{u}) (r : Prop) (σ : Fn M) (s : M.obj) :=
  Inside σ ∧ Strategy (ordinary M) r s ∧
    ∀ f, M.mem f (turns (ordinary M) r M.omega) → read M s f = (σ (address M r f)).v

def encode (r : Prop) (σ : Fn M) :=
  draw M (turns (ordinary M) r M.omega) (fun f => (σ (address M r f)).v)

theorem encode_spec (r : Prop) (v : Inside σ) : Represents M r σ (encode r σ) := by
  have e := draw_spec (turns (ordinary M) r M.omega)
    ((FnV.fixed v).call (addressD r (V.root M))).v
  have u : Maps M (turns (ordinary M) r M.omega) M.omega (encode r σ) :=
    e.maps fun _ _ => N.ok _
  refine ⟨v,⟨u,fun f h => ?_⟩,fun _ h => e.get h⟩
  have z := finite_node (T:=ordinary M) ((turns_iff _ _ _ _).mp h).1
  exact (words_iff _ _ _).mpr ⟨_,z.snoc_map (u.2 _ h)⟩

def keyNode (r : Prop) (k : N M) :=
  pick M.empty (fun f => M.mem f (turns (ordinary M) r M.omega) ∧ address M r f = k)

theorem keyNodeD (r : Prop) (v : Num C i) : V C (fun t => keyNode r (i t)) :=
  V.pick (r:=fun t f => M.mem f (turns (ordinary M) r M.omega) ∧ address M r f = i t)
    (V.const _) (((V.last C).mem (V.const _)).and ((addressD r (V.last C)).eq v.up))

theorem keyNode_read (u : M.mem f (turns (ordinary M) r M.omega)) :
    keyNode r (address M r f) = f := by
  apply pick_spec (p:=fun x => M.mem x (turns (ordinary M) r M.omega) ∧
    address M r x = address M r f) ⟨u,rfl⟩
  exact fun _ q => address_inj q.1 u q.2

def decode (M : Model.{u}) (r : Prop) (s : M.obj) (k : N M) :=
  if address M r (keyNode r k) = k ∧ M.mem (keyNode r k) (turns (ordinary M) r M.omega)
    then asN M (read M s (keyNode r k)) else 0

theorem decode_inside (M : Model.{u}) (r : Prop) (s : M.obj) : Inside (decode M r s) := by
  let k := Num.norm (V.root M)
  let u := keyNodeD r k
  exact graph_exists (Num.cond (((addressD r u).eq k).and (u.mem (V.const _)))
    (Num.norm ((V.const s).rd u)) (Num.const _))

theorem decode_unused (s : M.obj) (e : ¬ ∃ f, M.mem f (turns (ordinary M) r M.omega) ∧
    address M r f = n) : decode M r s n = 0 :=
  ite_eq_right (fun u => e ⟨_,u.2,u.1⟩)

theorem decode_spec (u : Strategy (ordinary M) r s) : Represents M r (decode M r s) s := by
  refine ⟨decode_inside _ _ _,u,fun f h => ?_⟩
  rw [decode,keyNode_read h,ite_eq_left (And.intro rfl h)]
  exact (as_num (u.1.2 _ h)).symm

theorem encode_decode (u : Strategy (ordinary M) r s) : encode r (decode M r s) = s := by
  have v := decode_spec u
  have w := encode_spec r v.1
  exact w.2.1.1.ext u.1 fun f h => (w.2.2 f h).trans (v.2.2 f h).symm

theorem Represents.at_segment (a : Represents M r σ s) (w : Plays M) (n : N M) :
    read M s (segment r w n) = (σ (keyAt r w n)).v := by
  rw [a.2.2 _ (segment_mem r w n),segment_read]

theorem obey_index (M : Model.{u}) (r : Prop) (s p : M.obj) :
    Follows M r s p ↔
      ∀ n : N M, read M p (index r n).v = read M s (cut p (index r n)) := by
  refine ⟨fun h n => h _ (index r n).ok (index_turn r n),fun h n _ v => ?_⟩
  have d := h (lo (div2 n))
  rwa [turn_index v] at d

theorem Represents.follow (a : Represents M r σ s) (w : Plays M) :
    Follows M r s (weave w) ↔ follows r σ w := by
  rw [obey_index]
  apply forall_congr'
  intro n
  change read M (weave w) (index r n).v = read M s (segment r w n) ↔ _
  rw [a.at_segment w n]
  unfold index keyAt Reach.key
  by_cases h : r
  · simp only [ite_eq_left h,weave_even]
    exact ⟨N.ext,congrArg N.v⟩
  simp only [ite_eq_right h,weave_odd]
  exact ⟨N.ext,congrArg N.v⟩

theorem Represents.winning (a : Represents M r σ s) (W : M.obj) :
    Winning (ordinary M) (board M W) r s ↔ ∀ w, ¬ counter W r σ w := by
  constructor
  · rintro ⟨_,v⟩ w ⟨b,t⟩
    exact t ((board_at W w).symm.trans (v _ (weave_path w) ((a.follow w).mpr b)))
  intro h
  refine ⟨a.2.1,fun p v g => ?_⟩
  have d : follows r σ (separate M p) := (a.follow _).mp (by rwa [weave_separate v])
  rw [board_iff,and_iff_right v]
  exact not_not.mp (fun t => h _ ⟨d,t⟩)

theorem board_wins_iff (M : Model.{u}) (W : M.obj) (r : Prop) :
    HasWin (ordinary M) (board M W) r ↔ IU823FO.Wins M W r := by
  rw [wins_iff_empty]
  constructor
  · rintro ⟨s,v⟩
    have a := decode_spec v.1
    exact ⟨_,a.1,(a.winning W).mp v⟩
  rintro ⟨σ,u,v⟩
  exact ⟨_,((encode_spec r u).winning W).mpr v⟩

theorem covered_board_wins (c : Cover T (ordinary M)) (W : M.obj)
    (w : HasWin T (preimage c (board M W)) r) : IU823FO.Wins M W r :=
  (board_wins_iff M W r).mp (descend_preimage c w)

end IU8111DC.TreeGame
