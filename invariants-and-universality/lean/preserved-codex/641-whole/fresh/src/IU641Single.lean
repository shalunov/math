import IU641Stable
/-! One free bit per stage. Only its own output row sees the input.
The rest of the shell realizes a dense test independently of the prefix. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open InvariantsUniversality.Chapter6
namespace TailLift
variable {s : Fn M} {R I x y B : M.obj}

open Bands
variable {r P F : M.obj}

def edgeAt (n : N M) := S (cp n n)
def fill (r : M.obj) (z n : N M) := band r z (edgeAt n)
def growTo (r : M.obj) (z n : N M) := S (plus n (lo (fill r z n)))
def bitRule (r P x : M.obj) (z i j : N M) :=
  (i = lo z ∧ j = val M P z ∧ digit M x i (hi z)) ∨
  (¬ (i = lo z ∧ j = val M P z) ∧ look (fill r z (val M P z)) (cp i j) ≠ 0)

structure Single (M : Model.{u}) (r P F : M.obj) : Prop extends Radii M P where
  step : ∀ z, val M P (S z) = growTo r z (val M P z)
  g : GraphOn M F (grid M) (grid M)
  bit : ∀ x, M.mem x (grid M) → ∀ z i j, Ring P z i j →
    (digit M (read M F x) i j ↔ bitRule r P x z i j)

theorem single (M : Model.{u}) (r : M.obj) : ∃ P F, Single M r P F := by
  have a : Step (growTo (M:=M) r) := by
    intro Δ C i j hi hj
    unfold growTo fill edgeAt
    repeat' first | with_reducible apply bandN | fo2
  obtain ⟨P,h,e⟩ := radii a (fun _ _ => ltS.mpr (leP _ _))
  obtain ⟨F,g,u⟩ := paint h (p:=bitRule r P) (by
    intro Δ C x z i j hx hz hi hj
    unfold bitRule digit fill edgeAt
    repeat' first | with_reducible apply bandN | with_reducible apply Num.look | fo2)
  exact ⟨P,F,h,e,g,u⟩

theorem Single.row (a : Single M r P F) (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    (i : N M) : read M (read M F x) i.v = read M (read M F y) i.v ↔
      read M x i.v = read M y i.v := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,v⟩ := real_disagreement (((space_spec _ _ _).mp hx).2 _)
      (((space_spec _ _ _).mp hy).2 _) ne
    let z := cp i j
    have b : Ring P z i (val M P z) :=
      ⟨.inr (refl _),llt (ll (cpL _ _) (a.large z)) (a.grow z),a.grow z⟩
    have p := a.bit x hx _ _ _ b
    have q := a.bit y hy _ _ _ b
    simp only [bitRule,digit,z,lo_cp,hi_cp,true_and,not_true_eq_false,false_and,or_false] at p q
    rw [e] at p
    exact v (p.symm.trans q)
  · intro e
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,v⟩ := real_disagreement (((space_spec _ _ _).mp (a.g.2 _ hx)).2 _)
      (((space_spec _ _ _).mp (a.g.2 _ hy)).2 _) ne
    obtain ⟨z,b⟩ := a.cover i j
    apply v
    apply (a.bit _ hx _ _ _ b).trans
    refine Iff.trans ?_ (a.bit _ hy _ _ _ b).symm
    unfold bitRule digit; rw [e]

theorem Single.reduce (a : Single M r P F) (hx : M.mem x (grid M)) (hy : M.mem y (grid M)) :
    E1 M (read M F x) (read M F y) ↔ E1 M x y :=
  exists_congr fun _ => forall_congr' fun i => imp_congr_right fun _ => a.row hx hy i

theorem Single.pass (a : Single M r P F) (d : DenseCode M r) (hx : M.mem x (grid M)) :
    Through M r (pack M (read M F x)) := by
  intro z
  let b := val M P z
  apply band_hits d (pack_real _ _) z (edgeAt b)
  intro q l u
  obtain ⟨i,j,rfl⟩ := cp_onto q
  have out : b < i ∨ b < j := by
    rcases split_lt b i with v|v
    · exact .inl v
    exact .inr ((split_lt _ _).resolve_right (fun w =>
      nlt (InternalJ.cp_mono v w) (Sle.mp l)))
  have c : Ring P z i j := by
    unfold Ring
    rw [a.step,growTo]
    exact ⟨out.imp le_of_lt le_of_lt,ltS.mpr (ll (le_of_lt (llt (cpL _ _) u)) (leQ _ _)),
      ltS.mpr (ll (le_of_lt (llt (cpR _ _) u)) (leQ _ _))⟩
  have no : ¬ (i = lo z ∧ j = val M P z) := by
    rintro ⟨rfl,rfl⟩
    exact out.elim (nlt (ll (row_le _) (a.large _))) (ir _)
  rw [pack_bit,a.bit _ hx _ _ _ c,bitRule]
  exact ⟨fun g => g.elim (fun h => (no ⟨h.1,h.2.1⟩).elim) And.right,
    fun h => .inr ⟨no,h⟩⟩

theorem Single.close (a : Single M r P F) (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    {n : N M} (c : Square M x y n) : Near (pack M (read M F x)) (pack M (read M F y)) n := by
  intro q l
  obtain ⟨i,j,rfl⟩ := cp_onto q
  obtain ⟨z,b⟩ := a.cover i j
  have t : z < n := llt (a.large z) (b.1.elim (fun h => llt (ll h (cpL _ _)) l)
    (fun h => llt (ll h (cpR _ _)) l))
  have m : hi z < n := by
    obtain ⟨u,v,rfl⟩ := cp_onto z
    rw [hi_cp]; exact llt (cpR _ _) t
  rw [pack_bit,pack_bit,a.bit _ hx _ _ _ b,a.bit _ hy _ _ _ b,bitRule,bitRule,
    c i _ (llt (cpL _ _) l) m]

end TailLift
end IU641.FO
