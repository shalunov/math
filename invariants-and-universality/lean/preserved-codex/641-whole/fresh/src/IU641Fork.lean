import IU641Settle
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}


def Fork (F : M.obj) (p j : N M) (x y z : M.obj) :=
  Cone p x ∧ Cone p y ∧
  TailFrom M (S j) (read M F x) (read M F z) ∧
  TailFrom M (S j) (read M F y) (read M F z) ∧
  read M (read M F x) j.v ≠ read M (read M F y) j.v ∧
  ∀ r d, r < S j → d < depth p → (digit M (read M F x) r d ↔ digit M (read M F y) r d)

theorem slotSq {u v : M.obj} (g : Square M x u a) (e : Square M y v a) (k : N M) :
    Square M (splice M x y k) (splice M u v k) a := by
  intro i j c d
  rw [digit,digit,seq_read (splice_seq _ _ _ _),seq_read (splice_seq _ _ _ _)]
  split
  · exact g i j c d
  · exact e i j c d

theorem identical (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    (h : TailFrom M k x y) : splice M x y k = x := by
  apply grid_ext (splice_grid hx hy k) hx
  intro i
  rw [seq_read (splice_seq _ _ _ _)]
  split
  next => rfl
  next e => exact (h i ((split_lt _ _).resolve_left e)).symm

/-- Two finite alternative heads up to a new cut k. Above the old
output cut they still split at j even after arbitrary common extensions.
They preserve all depths already used. -/
theorem fork (h : Reduction1 M F) (p : N M) :
    ∃ k j u v z a, K p < k ∧ L p ≤ j ∧ M.mem z (grid M) ∧
      ∀ w, M.mem w (grid M) → Square M z w a →
        Fork F p j (splice M (point u) w k) (splice M (point v) w k) w := by
  obtain ⟨k,j,z,c,hk,hj,hz,s,m,t,r⟩ :=
    next_cut h (hub_mem p).1 (rad p) (K p) (L p)
  obtain ⟨b,near⟩ := h.2.1 _ hz (plus (S j) (depth p))
  obtain ⟨x,y,hx,hy,ex,ey,tail,ne⟩ :=
    r z (plus c b) hz (sq_self _ _ _) (leP _ _)
  obtain ⟨d,nd⟩ := real_disagreement (((space_spec _ _ _).mp (h.1.2 _ hx)).2 _)
    (((space_spec _ _ _).mp (h.1.2 _ hy)).2 _) ne
  obtain ⟨f,uf⟩ := h.2.1 _ hx (S (plus j d))
  obtain ⟨g,vg⟩ := h.2.1 _ hy (S (plus j d))
  let a := plus (plus c b) (plus f g)
  obtain ⟨u,eu⟩ := approx M x a
  obtain ⟨v,ev⟩ := approx M y a
  refine ⟨k,j,u,v,y,a,hk,hj,hy,?_⟩
  intro w hw sw
  let X := splice M (point u) w k
  let Y := splice M (point v) w k
  have mx : M.mem X (grid M) := splice_grid (point_mem _) hw _
  have my : M.mem Y (grid M) := splice_grid (point_mem _) hw _
  have sx := slotSq eu sw k
  have sy := slotSq ev sw k
  rw [identical hx hy tail] at sx
  rw [identical hy hy (fun _ _ => rfl)] at sy
  have ax : Square M z X (plus c b) := sq_chain ex (sq_le sx (leP _ _))
  have ay : Square M z Y (plus c b) := sq_chain ey (sq_le sy (leP _ _))
  have aw : Square M z w c := sq_le (sq_chain ey (sq_le sw (leP _ _))) (leP _ _)
  have cover {l : M.obj} (ml : M.mem l (grid M)) (sl : Square M z l (plus c b)) :
      Cone p l := ⟨ml,sq_chain s (sq_le sl (ll m (leP _ _)))⟩
  refine ⟨cover mx ax,cover my ay,
    t _ _ mx hw (sq_le ax (leP _ _)) aw (splice_tail _ _ _),
    t _ _ my hw (sq_le ay (leP _ _)) aw (splice_tail _ _ _),?_,?_⟩
  · intro eq
    have l := uf _ mx (sq_le sx (ll (leP _ _) (leQ _ _))) j d
      (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
    have q := vg _ my (sq_le sy (ll (leQ _ _) (leQ _ _))) j d
      (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
    unfold digit X at l
    rw [eq] at l
    exact nd (l.trans q.symm)
  · intro i l ei el
    have le := tll ei (leP (S j) (depth p))
    have le' := tll el (leQ (S j) (depth p))
    exact (near _ mx (sq_le ax (leQ _ _)) i l le le').symm.trans
      (near _ my (sq_le ay (leQ _ _)) i l le le')

end Trio
end IU641.FO
