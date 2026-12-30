import FirstJump.Internal.Shifted.Recurrence
import RR.ModelPairSplit
import RR.ModelSparseMass
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
variable {P Q : Real M → Prop} {n b d l : N M} {r s t u : Real M}


def weave (rev : Bool) (r s : Real M) := if rev then join s r else join r s

theorem weaveD (rev : Bool) (a : RV A x) (c : RV A y) :
    RV A (fun z => weave rev (x z) (y z)) := by
  cases rev
  · exact a.join c
  exact c.join a

theorem weave_agree (rev : Bool) (a : Agree r s n) (c : Agree t u n) :
    Agree (weave rev r t) (weave rev s u) (ev n) := by
  cases rev
  · exact join_agree a c
  exact join_agree c a

theorem weave_parts {rev : Bool} (h : Agree (weave rev r t) (weave rev s u) (ev n)) :
    Agree r s n ∧ Agree t u n := by
  cases rev
  · exact agree_parts h
  exact (agree_parts (x:=t) (z:=r) (y:=u) (s:=s) h).symm

theorem join_surj (z : Real M) : ∃ r s, z = join r s := by
  let f := fun i => bit z (ev i)
  let g := fun i => bit z (S (ev i))
  let w := Num.norm (V.root M)
  have a : Inside f := graph_exists (bitD (RV.const z) (w.add w))
  have c : Inside g := graph_exists (bitD (RV.const z) (w.add w).s)
  refine ⟨tape f,tape g,Real.by_bit fun i => ?_⟩
  rcases parity i with ⟨j,rfl|rfl⟩
  · rw [ev,(join_spec _ _ _).1,a.bit_tape]
    exact (bit_bool z _).symm
  rw [ev,(join_spec _ _ _).2,c.bit_tape]
  exact (bit_bool z _).symm

theorem weave_surj (rev : Bool) (z : Real M) : ∃ r s, z = weave rev r s := by
  obtain ⟨r,s,e⟩ := join_surj z
  cases rev
  · exact ⟨r,s,e⟩
  exact ⟨s,r,e⟩

def part (rev : Bool) (P : Real M → Prop) (r s : Real M) := P (weave rev r s)

theorem partR (rev : Bool) (d : Region M P) (r : Real M) : Region M (part rev P r) :=
  fun y => d (weaveD rev (RV.const _) y)

theorem partL (rev : Bool) (e : Local (ev n) P) (r : Real M) : Local n (part rev P r) :=
  fun _ _ h => e _ _ (weave_agree rev (fun _ _ => rfl) h)

def rows (rev : Bool) (P : Real M → Prop) (n : N M) (r : Real M) :=
  size (part rev P r) n

theorem sliceRowD (rev : Bool) (p : Region M P) (n : N M)
    (a : RV A x) (w : Num A i) : D A (fun z => slice (part rev P (x z)) n (i z)) := by
  apply D.exR
  let y := RV.view (V.last A)
  exact (w.up.eq (cylD y (Num.const _))).and (p (weaveD rev a.up y))

theorem rowsM (rev : Bool) (p : Region M P) (n : N M) : Measured (rows rev P n) :=
  fun {_ _ x} a => countD (P:=fun z => slice (part rev P (x z)) n)
    (sliceRowD rev p n a.up (Num.norm (V.last _)))

theorem rowsW (rev : Bool) (e : Local (ev n) P) : Window n (rows rev P n) := by
  intro x y h
  apply congrArg (fun T => size T n)
  funext t
  exact propext ⟨e _ _ (weave_agree rev h (fun _ _ => rfl)),
    e _ _ (weave_agree rev (fun i l => (h i l).symm) (fun _ _ => rfl))⟩

def pack (rev : Bool) (c : Coins (pow n)) (w : N M) :=
  Cyl (weave rev (point c (lo w)) (sample (hi w))) (ev n)

theorem pack_eq (rev : Bool) (c : Coins (pow n)) (i : N M) (y : Real M) :
    pack rev c (cp i (Cyl y n)) = Cyl (weave rev (point c i) y) (ev n) := by
  rw [pack,lo_cp,hi_cp]
  exact (cyl_eq (weave_agree rev (fun _ _ => rfl) (agreeCyl (sample_mem _)))).symm

/-- Exact finite Fubini on the internal partitions, in both orders. -/
theorem pair_mass (rev : Bool) (p : Region M P) (e : Local (ev n) P)
    (c : Coins (pow n)) (h : c.width = n) :
    size P (ev n) = mass c (rows rev P n) := by
  let R := fun i => slice (part rev P (point c i)) n
  have d : SeqDef M R := fun i y => sliceRowD rev p n (pointD c i) y
  have v := pile_card (n:=pow n) d (measured_in c (rowsM rev p n))
    (fun _ _ => size_card (partR _ p _) _)
  let z := Num.norm (V.root M)
  have w : Inside (pack rev c) :=
    graph_exists (cylD (weaveD rev (pointD c z.lo) (sampleD z.hi)) (Num.const _))
  apply Card.value
  apply v.map w
  · rintro _ _ ⟨i,_,a,⟨x,rfl,_⟩,rfl⟩ ⟨j,_,b,⟨y,rfl,_⟩,rfl⟩ g
    rw [pack_eq,pack_eq] at g
    obtain ⟨u,k⟩ := weave_parts (agreeCyl (by rw [g]; exact own _ _ :
      InCyl (weave rev (point c j) y) (Cyl (weave rev (point c i) x) (ev n))))
    have t : Agree (point c i) (point c j) c.width := by rw [h];exact u
    have a₁ := (level_iff _ _).mp (c.full.has a)
    have b₁ := (level_iff _ _).mp (c.full.has b)
    rw [c.full.1 _ _ a b (a₁.trans ((cyl_eq t).trans b₁.symm)),cyl_eq k]
  intro w
  constructor
  · rintro ⟨z,rfl,t⟩
    obtain ⟨x,y,rfl⟩ := weave_surj rev z
    have a : Agree x (point c (Grid.digit c x)) n := by
      have w := point_eq c x
      rw [h] at w
      exact fun i l => (w i l).symm
    have q := weave_agree rev a (t:=y) (u:=y) (fun _ _ => rfl)
    refine ⟨_,⟨_,_,(Grid.digit_get c x).1,⟨y,rfl,e _ _ q t⟩,rfl⟩,?_⟩
    rw [pack_eq,cyl_eq q]
  rintro ⟨_,⟨i,_,_,⟨y,rfl,t⟩,rfl⟩,rfl⟩
  exact ⟨_,pack_eq _ _ _ _,t⟩

end FirstJump.Internal.Shifted
