import H8111Rules

/-! Moves pair a letter with a subset of the original history set. The projected word is formed by Replacement. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


def alphabet (T : Tree M) :=
  Chart.part M (productBox M T.alphabet (M.power T.nodes))
    (fun z => ∃ x R, M.mem x T.alphabet ∧ M.mem R (M.power T.nodes) ∧ z = M.ordered x R)

theorem letter (T : Tree M) (z : M.obj) :
    M.mem z (alphabet T) ↔ ∃ x R, M.mem x T.alphabet ∧ M.sub R T.nodes ∧ z = M.ordered x R := by
  have d : D (base M) (fun z => ∃ x R, M.mem x T.alphabet ∧ M.mem R (M.power T.nodes) ∧
      z = M.ordered x R) := by fo
  rw [alphabet,Chart.part_spec d]
  constructor
  · rintro ⟨_,x,R,h,u,v⟩
    exact ⟨x,R,h,(M.power_spec _ _).mp u,v⟩
  rintro ⟨x,R,h,u,rfl⟩
  have v := (M.power_spec _ _).mpr u
  exact ⟨product_mem h v,x,R,h,v,rfl⟩

theorem pair_letter (a : M.mem x T.alphabet) (e : M.sub R T.nodes) :
    M.mem (M.ordered x R) (alphabet T) := (letter _ _).mpr ⟨x,R,a,e,rfl⟩

theorem letter_first (e : M.mem z (alphabet T)) : M.mem (firstObj M z) T.alphabet := by
  obtain ⟨x,R,a,_,rfl⟩ := (letter T z).mp e
  rwa [fst_pair]

theorem letter_exact (e : M.mem z (alphabet T)) :
    M.ordered (firstObj M z) (secondObj M z) = z := by
  obtain ⟨x,R,_,_,rfl⟩ := (letter T z).mp e
  rw [fst_pair,snd_pair]

def plain (z : M.obj) (n : N M) := draw M n.v (fun i => firstObj M (read M z i))

theorem plainD (v : V C a) (m : Num C i) :
    V C (fun t => plain (a t) (i t)) :=
  drawD (F:=fun t x => firstObj M (read M (a t) x)) m.v
    (IU8111.fstD (v.up.rd (V.last C)))

theorem plain_exact (z : M.obj) (n : N M) :
    Exact M n.v (fun x => firstObj M (read M z x)) (plain z n) :=
  draw_spec _ (IU8111.fstD ((V.const z).rd (V.root M)))

theorem plain_get (z : M.obj) (u : m < n) :
    read M (plain z n) m.v = firstObj M (read M z m.v) :=
  (plain_exact z n).get u

theorem plain_map (e : Maps M X (alphabet T) z) (s : M.sub n.v X) :
    Maps M n.v T.alphabet (plain z n) :=
  (plain_exact z n).maps fun i h => letter_first (e.2 _ (s i h))

theorem plain_zero (M : Model.{u}) (z : M.obj) : plain z (0 : N M) = M.empty := by
  apply M.ext; intro t
  rw [plain_exact]
  exact ⟨fun ⟨_,e,_⟩ => (M.empty_spec _ e).elim,fun e => (M.empty_spec _ e).elim⟩

def carried (T : Tree M) (z : M.obj) (n : N M) :=
  if n = 0 then T.nodes else secondObj M (read M z (IU823FO.pred n).v)

theorem carriedD (T : Tree M) (u : V C a) (v : Num C i) :
    V C (fun t => carried T (a t) (i t)) :=
  V.ite (v.eq (Num.const _)) (V.const _) (IU8111.sndD (u.rd v.pred.v))

theorem carried_zero (T : Tree M) (z : M.obj) : carried T z 0 = T.nodes :=
  ite_eq_left rfl

theorem carried_s (T : Tree M) (z : M.obj) (n : N M) :
    carried T z (S n) = secondObj M (read M z n.v) := by
  rw [carried,ite_eq_right (sn n),pred_s]

def Agrees (z y : M.obj) (n : N M) :=
  ∀ i : N M, i < n → read M z i.v = read M y i.v

theorem agree_plain (e : Agrees z y n) (l : m ≤ n) : plain z m = plain y m := by
  apply M.ext; intro t
  rw [plain_exact,plain_exact]
  apply exists_congr; intro w
  apply and_congr_right; intro h
  dsimp only
  rw [show read M z w = read M y w from e ⟨w,down m w h⟩ (tll h l)]

theorem agree_carried (e : Agrees z y n) (T : Tree M) (l : m ≤ n) :
    carried T z m = carried T y m := by
  rcases casesN m with rfl|⟨j,rfl⟩
  · rw [carried_zero,carried_zero]
  rw [carried_s,carried_s,e j (Sle.mp l)]

theorem plain_cut (e : Maps M n.v (alphabet T) z) (l : m ≤ n) :
    cut (plain z n) m = plain z m := by
  apply ((plain_map e (sub_of_le (refl n))).clip (sub_of_le l)).extN (plain_map e (sub_of_le l))
  intro i w
  rw [clip_get _ w,plain_get _ (tll w l),plain_get _ w]

theorem plain_step (e : Maps M n.v (alphabet T) z) (l : m < n) :
    plain z (S m) = snoc (plain z m) m (firstObj M (read M z m.v)) := by
  have h := (plain_map e (sub_of_le (refl n))).split (sub_of_le (Sle.mpr l))
  rwa [plain_cut e (Sle.mpr l),plain_cut e (le_of_lt l),plain_get _ l] at h

theorem plain_snoc (e : Maps M n.v (alphabet T) z) (v : M.mem x T.alphabet)
    (w : M.sub R T.nodes) :
    plain (snoc z n (M.ordered x R)) (S n) = snoc (plain z n) n x := by
  have a : Agrees (snoc z n (M.ordered x R)) z n := fun _ l => snoc_old _ _ l
  rw [plain_step (e.snoc_map (pair_letter v w)) (next n),agree_plain a (refl _),
    snoc_last,fst_pair]

end IU8111DC.TreeGame.Challenge
