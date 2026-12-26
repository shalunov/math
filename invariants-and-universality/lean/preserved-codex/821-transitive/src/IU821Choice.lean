import IU821Play

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

def OddPart (M : Z) (P : Z → Z → Prop) (y : Z) : Prop :=
  ∀ k ∈ numbers, ∀ b ∈ numbers, pair k b ∈ y →
    ∃ d ∈ M, plus M k k d ∧ ∃ e ∈ M, suc M d e ∧ P e b

theorem oddPart_iff (z : ZFModel M) {P : Z → Z → Prop} {p : ℕ → ℕ}
    (pr : ∀ j b, P (nat j) b ↔ nat (p j) = b) (q : ℕ → ℕ) :
    OddPart M P (playCode q) ↔ (fun k => p (2*k+1)) = q := by
  constructor
  · intro h
    funext k
    obtain ⟨d,hd,a,e,he,r,m⟩ := h _ (nat_mem_numbers k) _ (nat_mem_numbers (q k))
      ((mem_graph _ k _).mpr rfl)
    obtain rfl := (plus_iff z k k hd).mp a
    have eq := (suc_iff z (z.nat_mem _) he).mp r
    rw [← nat_suc,← two_mul] at eq
    rw [eq,pr] at m
    exact nat_injective m
  · rintro rfl k hk b _ t
    obtain ⟨n,rfl⟩ := mem_range.mp hk
    have eq := (mem_graph _ n _).mp t
    refine ⟨_,z.nat_mem (n+n),(plus_iff z _ _ (z.nat_mem _)).mpr rfl,_,z.nat_mem (n+n+1),
      (suc_iff z (z.nat_mem _) (z.nat_mem _)).mpr (nat_suc _),(pr _ _).mpr ?_⟩
    rw [← two_mul]; exact eq

theorem oddFormula (z : ZFModel M) {C : Context M}
    {Y : C.Space → Z} (y : C.Reads Y)
    (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 0))
    (P : C.Space → Z → Z → Prop)
    (h : C.more.more.more.more.Expresses (fun a =>
      P a.2.2.2.2 a.1.val a.2.2.1.val)) :
    C.Expresses (fun a => OddPart M (P a) (Y a)) := by
  unfold OddPart
  apply ball z N
  apply ball z N.lift
  apply Expresses.imp ((C.here.lift.opair C.more.here z).mem y.lift.lift)
  apply existsIn
  apply Expresses.conj (plus_arith z C.here.lift.lift C.here.lift.lift C.more.more.here
    o.lift.lift.lift)
  apply existsIn
  exact (succFormula C.more.more.here.lift C.more.more.more.here).conj h

def Challenge (M D p : Z) : Prop :=
  ∃ n ∈ numbers, pair (nat 0) n ∈ p ∧ ∃ y ∈ plays M, pair n y ∈ D ∧
    OddPart M (fun j b => pair j b ∈ p) y

theorem challenge_iff (z : ZFModel M) (D : Z) (p : ℕ → ℕ) :
    Challenge M D (playCode p) ↔ playIn M (fun k => p (2*k+1)) ∧
      pair (nat (p 0)) (playCode fun k => p (2*k+1)) ∈ D := by
  have eq (q : ℕ → ℕ) := oddPart_iff z (P:=fun j b => pair j b ∈ playCode p)
    (p:=p) (fun j b => mem_graph _ j b) q
  constructor
  · rintro ⟨n,_,h,y,hy,r,m⟩
    obtain rfl := (mem_graph _ 0 _).mp h
    obtain ⟨q,hq,rfl⟩ := mem_plays.mp hy
    obtain rfl := (eq q).mp m
    exact ⟨hq,r⟩
  · rintro ⟨hq,r⟩
    exact ⟨_,nat_mem_numbers _,(mem_graph _ _ _).mpr rfl,_,playCode_mem hq,r,(eq _).mpr rfl⟩

theorem challenge_game (z : ZFModel M) (d : AD M) {D : Z} (hD : D ∈ M) :
    Determined M (fun p => ¬ Challenge M D (playCode p)) := by
  let v := [D,plays M,numbers,nat 0]
  apply d.forFormula z v (by simp [v,hD,z.plays_mem,z.infinity,z.nat_mem])
    (fun p => ¬ Challenge M D p) _ _ (fun _ _ => Iff.rfl)
  let C := root M v
  have D' := param (v:=v) hD 0 (by simp [v]) rfl
  have Y := param (v:=v) z.plays_mem 1 (by simp [v]) rfl
  have N := param (v:=v) z.infinity 2 (by simp [v]) rfl
  have o := param (v:=v) (z.nat_mem 0) 3 (by simp [v]) rfl
  apply Expresses.neg
  unfold Challenge
  apply bex z N.lift
  apply Expresses.conj ((o.lift.lift.opair C.more.here z).mem C.here.lift)
  apply bex z Y.lift.lift
  apply Expresses.conj ((C.more.here.lift.opair C.more.more.here z).mem D'.lift.lift.lift)
  let B := C.more.more.more
  apply oddFormula z C.more.more.here N.lift.lift.lift o.lift.lift.lift
    (fun a j b => pair j b ∈ a.2.2.1.val)
  exact (B.more.more.more.here.opair B.more.here.lift.lift z).mem
    C.here.lift.lift.lift.lift.lift.lift

def answers (s : List ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  fun k => run s (fun _ => n) true (2*k+1)

theorem choice_graph (z : ZFModel M) {s : List ℕ → ℕ} (hs : strategyCode s ∈ M)
    (h : ∀ n, playIn M (answers s n)) :
    graph (fun n => playCode (answers s n)) ∈ M := by
  let v := [strategyCode s,plays M,numbers,nat 0]
  let P := fun u => ∃ n ∈ numbers, ∃ y ∈ plays M,
    u = pair n y ∧ OddPart M (RunDigit M (strategyCode s) n true) y
  have hm : ZFSet.sep P (prod numbers (plays M)) ∈ M := by
    apply z.separate (z.ground.prod z.infinity z.plays_mem) v
      (by simp [v,hs,z.plays_mem,z.infinity,z.nat_mem])
    let C := root M v
    have S := param (v:=v) hs 0 (by simp [v]) rfl
    have Y := param (v:=v) z.plays_mem 1 (by simp [v]) rfl
    have N := param (v:=v) z.infinity 2 (by simp [v]) rfl
    have o := param (v:=v) (z.nat_mem 0) 3 (by simp [v]) rfl
    unfold P
    apply bex z N.lift
    apply bex z Y.lift.lift
    apply Expresses.conj (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z))
    let B := C.more.more.more
    apply oddFormula z C.more.more.here N.lift.lift.lift o.lift.lift.lift
      (fun a => RunDigit M (strategyCode s) a.2.1.val true)
    exact runDigitFormula z S.lift.lift.lift.lift.lift.lift.lift
      C.more.here.lift.lift.lift.lift.lift true B.more.more.more.here B.more.here.lift.lift
      N.lift.lift.lift.lift.lift.lift.lift o.lift.lift.lift.lift.lift.lift.lift
  have r (n : ℕ) (q : ℕ → ℕ) :
      OddPart M (RunDigit M (strategyCode s) (nat n) true) (playCode q) ↔ answers s n = q :=
    oddPart_iff z (runDigit_iff z s (i:=true) (q:=fun _ => n) (Q:=nat n)
      (show ∀ _ : ℕ, nat n = nat n from fun _ => rfl)) q
  convert hm using 1
  apply ZFSet.ext
  intro u
  rw [mem_sep]
  constructor
  · intro a
    obtain ⟨n,rfl⟩ := mem_range.mp a
    exact ⟨pair_mem_prod.mpr ⟨nat_mem_numbers n,playCode_mem (h n)⟩,_,nat_mem_numbers _,
      _,playCode_mem (h n),rfl,(r n _).mpr rfl⟩
  · rintro ⟨_,n,hn,y,hy,rfl,t⟩
    obtain ⟨k,rfl⟩ := mem_range.mp hn
    obtain ⟨q,_,rfl⟩ := mem_plays.mp hy
    obtain rfl := (r _ _).mp t
    exact mem_range.mpr ⟨k,rfl⟩


/-- Countable choice for arbitrary internal families of inhabited sets
of Baire reals. The entire selected sequence belongs to the model. -/
theorem AD.real_choice (d : AD M) (z : ZFModel M) {D : Z} (hD : D ∈ M)
    (inh : ∀ n : ℕ, ∃ q, playIn M q ∧ pair (nat n) (playCode q) ∈ D) :
    ∃ f : ℕ → ℕ → ℕ, graph (fun n => playCode (f n)) ∈ M ∧
      ∀ n, playIn M (f n) ∧ pair (nat n) (playCode (f n)) ∈ D := by
  obtain ⟨i,s,hs,win⟩ := challenge_game z d hD
  cases i
  · obtain ⟨q,hq,a⟩ := inh (s [])
    have p := run_mem z hs (i:=false) (q:=q) (Q:=playCode q) hq rfl
    have bad := (win _ p (run_follows _ _ _)).mpr rfl
    have eq : (fun k => run s q false (2*k+1)) = q := funext (run_against s q false)
    have first : run s q false 0 = s [] := by
      rw [run_eq]; simp [move,before]
    apply False.elim
    apply bad
    rw [challenge_iff z,eq,first]
    exact ⟨hq,a⟩
  · have all (n : ℕ) : playIn M (answers s n) ∧
        pair (nat n) (playCode (answers s n)) ∈ D := by
      have aq : Against true (fun _ => n) (nat n) := show ∀ _ : ℕ, nat n = nat n from
        fun _ => rfl
      have p := run_mem z hs (z.nat_mem _) aq
      have r := win _ p (run_follows _ _ _)
      have ok := not_not.mp (mt r.mp (by decide))
      have first : run s (fun _ => n) true 0 = n := run_against _ _ true 0
      rw [challenge_iff z,first] at ok
      exact ok
    exact ⟨answers s,choice_graph z hs (fun n => (all n).1),all⟩

end IU821Internal

