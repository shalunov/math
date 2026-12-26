import L821Ops

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.ClassHitTests
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]

theorem IFun.taggable {f : X → Y} {g : X → W} (a : IFun z f) (b : IFun z g) :
    IPred z (fun x => tag M (f x) = tag M (g x)) := by
  have p : IPred z (fun d : Y × W => tag M d.1 = tag M d.2) :=
    IPred.binaryTest z [] (by simp) Eq ((here _).lift.eq (here _)) fun _ _ => Iff.rfl
  exact p.pull (a.zip b)

theorem IFun.included {f : X → Y} {g : X → W} (a : IFun z f) (b : IFun z g) :
    IPred z (fun x => tag M (f x) ⊆ tag M (g x)) := by
  have p : IPred z (fun d : Y × W => tag M d.1 ⊆ tag M d.2) :=
    IPred.binaryTest z [] (by simp) (fun s t => s ⊆ t)
      ((here _).lift.subset (here _) z) fun _ _ => Iff.rfl
  exact p.pull (a.zip b)

theorem IFun.readsWord {w : X → Word} {x : X → IC M} (a : IFun z w) (b : IFun z x) :
    IPred z (fun i => (x i).val ∈ rawCylinder (w i)) := by
  have p : IPred z (fun d : Word × IC M => d.2.val ∈ rawCylinder d.1) := by
    let v := [numbers,nat 1]
    apply IPred.binaryTest z v (by simp [v,z.infinity,z.nat_mem]) Matches
    · let C := root M v
      let D := C.more.more.more
      have N := param (v:=v) z.infinity 0 (by simp [v]) rfl
      have o := param (v:=v) (z.nat_mem 1) 1 (by simp [v]) rfl
      unfold Matches
      apply ball z N.lift.lift.lift
      apply ball z N.lift.lift.lift.lift
      exact ((D.here.lift.opair D.more.here z).mem C.more.here.lift.lift.lift).imp
        ((D.here.lift.mem C.more.more.here.lift.lift).iff
          (D.more.here.eq o.lift.lift.lift.lift.lift))
    exact fun _ _ => matches_iff _ _
  exact p.pull (a.zip b)

theorem list_domain (w : List ℕ) (k : ℕ) : DomainAt (listCode w) (nat k) ↔ k = w.length := by
  let p := fun i : ℕ => (w[i]?).getD 0
  have e : w = before p w.length := by
    apply List.ext_getElem
    · simp [before]
    · intro j _ _
      simp [before,p]
  conv_lhs => rw [e]
  exact domain_before _ _ _

theorem IFun.lengthVia {f : X → Y} {l : Y → ℕ} (a : IFun z f)
    (e : ∀ w : Y, ∀ k : ℕ, DomainAt (tag M w) (nat k) ↔ k = l w) :
    IFun z (fun x => l (f x)) := by
  have p : IFun z l := by
    let v := [numbers]
    apply IFun.test z _ v (by simp [v,z.infinity]) DomainAt
    · let C := root M v
      let D := C.more.more.more
      have N := param (v:=v) z.infinity 0 (by simp [v]) rfl
      unfold DomainAt
      apply ball z N.lift.lift.lift
      apply Expresses.iff (D.here.mem C.more.more.here.lift)
      apply bex z N.lift.lift.lift.lift
      exact (D.here.lift.opair D.more.here z).mem C.more.here.lift.lift.lift
    exact fun w k => (e w k).trans eq_comm
  exact p.comp a

theorem IFun.len {f : X → List ℕ} (a : IFun z f) : IFun z (fun x => (f x).length) :=
  a.lengthVia (l:=List.length) list_domain

theorem IFun.wlen {f : X → Word} (a : IFun z f) : IFun z (fun x => (f x).length) :=
  a.lengthVia (l:=List.length) word_domain

def tailOf : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, j+1 => (tailOf k j).unpair.2

theorem tail_shift (k j : ℕ) : tailOf k (j+1) = tailOf k.unpair.2 j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tailOf,ih,tailOf]

def readEntry (k j : ℕ) := (tailOf k.unpair.2 j).unpair.1

theorem entry_at (k j : ℕ) (h : j < (readList k).length) :
    (readList k)[j] = readEntry k j := by
  have aux (n b i : ℕ) (l : i < (unpack n b).length) :
      (unpack n b)[i] = (tailOf b i).unpair.1 := by
    induction n generalizing b i with
    | zero => simp [unpack] at l
    | succ n ih =>
      cases i
      · rfl
      · simp only [unpack,List.getElem_cons_succ,tail_shift]
        exact ih _ _ _
  exact aux _ _ _ h

theorem readList_length (k : ℕ) : (readList k).length = k.unpair.1 := by
  have aux (n b : ℕ) : (unpack n b).length = n := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => simp [unpack,ih]
  exact aux _ _

theorem IFun.entry {f g : X → ℕ} (a : IFun z f) (b : IFun z g) :
    IFun z (fun x => readEntry (f x) (g x)) := by
  have t := IFun.iter (p:=tailOf) (IFun.id z ℕ) (IFun.snd z ℕ ℕ).split.app2
    (fun _ => rfl) (fun _ _ => rfl)
  exact (t.comp (a.split.app2.zip b)).split.app1

theorem nth_eq {u : List ℕ} {n : ℕ} {a : ℕ → ℕ} :
    u.length = n ∧ (∀ i < n, pair (nat i) (nat (a i)) ∈ listCode u) ↔ before a n = u := by
  constructor
  · rintro ⟨h,f⟩
    apply List.ext_getElem
    · simp [before,h]
    intro i l _
    have il : i < n := by simpa [before] using l
    exact (show (before a n)[i] = a i by simp [before]).trans
      (digit_mem.mp (f i il)).choose_spec.symm
  · rintro rfl
    exact ⟨by simp [before],fun i l => before_digit.mpr ⟨l,rfl⟩⟩

theorem IFun.beforeOf {f : X → ℕ → ℕ} {g : X → ℕ}
    (a : IFun z (fun p : X × ℕ => f p.1 p.2)) (b : IFun z g) :
    IFun z (fun x => before (f x) (g x)) := by
  let s := IFun.fst z X (List ℕ)
  let t := IFun.snd z X (List ℕ)
  let i := IFun.snd z (X × List ℕ) ℕ
  have v := a.comp ((s.up ℕ).zip i)
  have r := ((i.lt (b.comp (s.up ℕ))).imp ((i.zip v).memOf (t.up ℕ))).all
  exact IFun.unique z ((t.len.equal (b.comp s)).and r) fun _ _ => nth_eq

theorem IFun.asList {f : X → ℕ} (a : IFun z f) :
    IFun z (fun x => readList (f x)) := by
  have t := IFun.beforeOf (f:=fun x => readEntry (f x))
    ((a.up ℕ).entry (IFun.snd z X ℕ)) a.split.app1
  refine t.congr fun x => nth_eq.mp ⟨readList_length _,?_⟩
  intro i h
  have l : i < (readList (f x)).length := by rwa [readList_length]
  exact digit_mem.mpr ⟨l,entry_at _ _ _⟩

theorem IPred.asDigit {P : X → Prop} (p : IPred z P) [DecidablePred P] :
    IFun z (fun x => (decide (P x)).toNat) := by
  refine (IFun.cond p (IFun.const z X (1:ℕ)) (IFun.const z X (0:ℕ))).congr ?_
  intro x
  by_cases h : P x <;> simp [h]

theorem IFun.asWord {f : X → ℕ} (a : IFun z f) :
    IFun z (fun x => readWord (f x)) := by
  have c := (((a.up ℕ).entry (IFun.snd z X ℕ)).equal (IFun.const z _ (1:ℕ))).asDigit
  have v := IFun.beforeOf (f:=fun x j => (decide (readEntry (f x) j = 1)).toNat)
    c a.split.app1
  have h : IFun z (fun x => (readWord (f x)).map Bool.toNat) := by
    refine v.congr fun x => nth_eq.mp ⟨by simp [readWord,readList_length],?_⟩
    intro i l
    have r : i < (readList (f x)).length := by rwa [readList_length]
    refine digit_mem.mpr ⟨by simp [readWord,r],?_⟩
    simp [readWord,entry_at]
    apply congrArg Bool.toNat
    exact Bool.eq_iff_iff.mpr (by simp)
  apply IFun.unique z ((h.up Word).taggable (IFun.snd z X Word))
  exact fun _ _ => bitWord_inj.eq_iff

theorem IFun.inBan {f : X → ℕ} {w : X → Word} (a : IFun z f) (b : IFun z w) :
    IPred z (fun x => w x ∈ readBan (f x)) := by
  let d := IFun.snd z X ℕ
  have r := ((d.lt (a.split.app1.up ℕ)).and
    (((a.up ℕ).entry d).asWord.equal (b.up ℕ))).ex
  refine r.congr fun i => ?_
  simp only [readBan,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · rintro ⟨j,l,e⟩
    have h : j < (readList (f i)).length := by rwa [readList_length]
    exact ⟨j,by simpa using h,by rwa [List.getElem_map,entry_at]⟩
  · rintro ⟨j,h,e⟩
    simp only [List.length_map,readList_length] at h
    rw [List.getElem_map,entry_at] at e
    exact ⟨j,h,e⟩

theorem IFun.hits {f : X → ℕ} {x : X → IC M} (a : IFun z f) (b : IFun z x) :
    IPred z (fun t => (x t).val ∈ (readBan (f t)).carrier) := by
  let w := IFun.snd z X Word
  exact (((a.up Word).inBan w).and (w.readsWord (b.up Word))).ex.congr
    fun i => (ClopenCode.carrier_mem (C:=readBan (f i)) (x:=(x i).val)).symm

end IU821Internal

