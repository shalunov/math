import IU821Avoid
import IU821Paste
import IU821Finite

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

/-! Sets of game data are coded with existing ZFSet tags. Every
closure operation below exhibits a membership Separation instance. -/
class GameData (M : Z) (X : Type) where
  code : X → Z
  inj : Function.Injective code
  resident : ZFModel M → ZFSet.range code ∈ M

def tag (M : Z) {X : Type} [GameData M X] : X → Z := GameData.code (M:=M)
def space (M : Z) (X : Type) [GameData M X] : Z := ZFSet.range (tag M (X:=X))

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]

theorem tag_inj : Function.Injective (tag M (X:=X)) := GameData.inj (M:=M)
theorem space_mem (z : ZFModel M) (X : Type) [GameData M X] : space M X ∈ M :=
  GameData.resident z
theorem tag_in (M : Z) (x : X) [GameData M X] : tag M x ∈ space M X :=
  mem_range.mpr ⟨x,rfl⟩
theorem tag_mem (z : ZFModel M) (x : X) : tag M x ∈ M :=
  z.down (space_mem z X) (tag_in M x)

instance : GameData M ℕ where
  code := nat
  inj := nat_injective
  resident := fun z => z.infinity

instance : GameData M (List ℕ) where
  code := listCode
  inj := list_injective
  resident := by
    intro z
    have e : ZFSet.range listCode = histories M := by
      apply ZFSet.ext
      intro u
      constructor
      · intro h
        obtain ⟨w,rfl⟩ := mem_range.mp h
        exact list_history z w
      · intro h
        obtain ⟨w,rfl⟩ := histories_words _ h
        exact mem_range.mpr ⟨w,rfl⟩
    rw [e]; exact histories_mem z

instance : GameData M (List Bool) where
  code := wordCode
  inj := bitWord_inj
  resident := fun z => binary_mem z

abbrev IC (M : Z) := {x : Tape // realIn M x}
abbrev IP (M : Z) := {p : ℕ → ℕ // playIn M p}

instance : GameData M (IC M) where
  code := fun x => real x.val
  inj := by
    intro x y e
    exact Subtype.ext (real_injective e)
  resident := by
    intro z
    convert z.ipow_mem z.infinity using 1
    apply ZFSet.ext
    intro u
    rw [mem_range,mem_tapes]
    exact ⟨fun ⟨x,r⟩ => ⟨x.val,x.property,r.symm⟩,fun ⟨x,h,r⟩ => ⟨⟨x,h⟩,r.symm⟩⟩

instance : GameData M (IP M) where
  code := fun x => playCode x.val
  inj := by
    intro x y e
    exact Subtype.ext (playCode_injective e)
  resident := by
    intro z
    convert z.plays_mem using 1
    apply ZFSet.ext
    intro u
    rw [mem_range,mem_plays]
    exact ⟨fun ⟨x,r⟩ => ⟨x.val,x.property,r.symm⟩,fun ⟨x,h,r⟩ => ⟨⟨x,h⟩,r.symm⟩⟩

instance : GameData M (X × Y) where
  code := fun t => pair (tag M t.1) (tag M t.2)
  inj := by
    intro x y e
    obtain ⟨l,r⟩ := pair_injective e
    exact Prod.ext (tag_inj l) (tag_inj r)
  resident := by
    intro z
    convert z.ground.prod (space_mem z X) (space_mem z Y) using 1
    refine ZFSet.ext fun t => ?_
    rw [mem_range,mem_prod]
    constructor
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact ⟨_,tag_in M x,_,tag_in M y,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨x,rfl⟩ := mem_range.mp hx
      obtain ⟨y,rfl⟩ := mem_range.mp hy
      exact ⟨(x,y),rfl⟩

def pool (M : Z) {X : Type} [GameData M X] (P : X → Prop) : Z :=
  ZFSet.range (fun x : {x // P x} => tag M x.val)
structure IPred (z : ZFModel M) (P : X → Prop) : Prop where
  mem : pool M P ∈ M
structure IFun (z : ZFModel M) (f : X → Y) : Prop where
  rel : IPred z (fun a : X × Y => f a.1 = a.2)

theorem in_pool {P : X → Prop} {x : X} : tag M x ∈ pool M P ↔ P x := by
  constructor
  · intro h
    obtain ⟨⟨y,p⟩,e⟩ := mem_range.mp h
    exact tag_inj e ▸ p
  · exact fun h => mem_range.mpr ⟨⟨x,h⟩,rfl⟩

theorem in_rel {P : X × Y → Prop} {x : X} {y : Y} :
    pair (tag M x) (tag M y) ∈ pool M P ↔ P (x,y) := in_pool (x:=(x,y))

theorem IPred.of_test (z : ZFModel M) {P : X → Prop} (v : List Z)
    (hv : ∀ x ∈ v, x ∈ M) (Q : Z → Prop)
    (h : (root M v).more.Expresses (fun a => Q a.1.val))
    (e : ∀ x : X, Q (tag M x) ↔ P x) : IPred z P := by
  constructor
  convert z.separate (space_mem z X) v hv Q h using 1
  apply ZFSet.ext
  intro u
  rw [mem_sep]
  constructor
  · intro h
    obtain ⟨⟨x,p⟩,rfl⟩ := mem_range.mp h
    exact ⟨tag_in M x,(e x).mpr p⟩
  · rintro ⟨hu,t⟩
    obtain ⟨x,rfl⟩ := mem_range.mp hu
    exact in_pool.mpr ((e x).mp t)

variable {P Q : X → Prop} {f : X → Y} {g : X → W}

theorem IPred.congr (p : IPred z P) (e : ∀ x, P x ↔ Q x) : IPred z Q :=
  (show P = Q from funext fun i => propext (e i)) ▸ p

theorem IFun.congr {h : X → Y} (p : IFun z f) (e : ∀ x, f x = h x) : IFun z h :=
  (funext e : f = h) ▸ p

theorem IPred.and (p : IPred z P) (q : IPred z Q) : IPred z (fun x => P x ∧ Q x) := by
  let v := [pool M P,pool M Q]
  apply IPred.of_test z v (by simp [v,p.mem,q.mem]) (fun t => t ∈ pool M P ∧ t ∈ pool M Q)
  · exact ((here _).mem (param (v:=v) p.mem 0 (by simp [v]) rfl).lift).conj
      ((here _).mem (param (v:=v) q.mem 1 (by simp [v]) rfl).lift)
  exact fun _ => and_congr in_pool in_pool

theorem IPred.not (p : IPred z P) : IPred z (fun x => ¬P x) := by
  let v := [pool M P]
  apply IPred.of_test z v (by simp [v,p.mem]) (fun t => t ∉ pool M P)
  · exact ((here _).mem (param (v:=v) p.mem 0 (by simp [v]) rfl).lift).neg
  exact fun _ => not_congr in_pool

theorem IPred.or (p : IPred z P) (q : IPred z Q) : IPred z (fun x => P x ∨ Q x) :=
  (p.not.and q.not).not.congr fun _ => by tauto

theorem IPred.imp (p : IPred z P) (q : IPred z Q) : IPred z (fun x => P x → Q x) :=
  (p.and q.not).not.congr fun _ => by tauto

theorem IPred.iff (p : IPred z P) (q : IPred z Q) : IPred z (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem IPred.ex {T : X × Y → Prop} (p : IPred z T) :
    IPred z (fun x => ∃ y, T (x,y)) := by
  let v := [pool M T,space M Y]
  have b := space_mem z Y
  apply IPred.of_test z v (by simp [v,p.mem,b]) (fun t => ∃ y ∈ space M Y, pair t y ∈ pool M T)
  · let C := root M v
    apply bex z (param (v:=v) b 1 (by simp [v]) rfl).lift
    exact (C.here.lift.opair C.more.here z).mem (param (v:=v) p.mem 0 (by simp [v]) rfl).lift.lift
  intro x
  constructor
  · rintro ⟨y,hy,a⟩
    obtain ⟨y,rfl⟩ := mem_range.mp hy
    exact ⟨y,in_rel.mp a⟩
  · exact fun ⟨y,a⟩ => ⟨_,tag_in M y,in_rel.mpr a⟩

theorem IPred.all {T : X × Y → Prop} (p : IPred z T) :
    IPred z (fun x => ∀ y, T (x,y)) :=
  p.not.ex.not.congr fun _ => by simp


theorem IPred.binaryTest (z : ZFModel M) {T : X × Y → Prop} (v : List Z)
    (hv : ∀ x ∈ v, x ∈ M) (F : Z → Z → Prop)
    (h : (root M v).more.more.more.Expresses (fun a => F a.2.1.val a.1.val))
    (e : ∀ x y, F (tag M x) (tag M y) ↔ T (x,y)) : IPred z T := by
  apply IPred.of_test z v hv (fun t => ∃ x ∈ M, ∃ y ∈ M, t = pair x y ∧ F x y)
  · let C := root M v
    apply existsIn
    apply existsIn
    exact (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z)).conj h
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨a,_,b,_,eq,r⟩
    obtain ⟨rfl,rfl⟩ := pair_injective eq
    exact (e x y).mp r
  · exact fun r => ⟨_,tag_mem z x,_,tag_mem z y,rfl,(e x y).mpr r⟩

theorem IFun.test (z : ZFModel M) (f : X → Y) (v : List Z) (hv : ∀ x ∈ v, x ∈ M)
    (F : Z → Z → Prop)
    (h : (root M v).more.more.more.Expresses (fun a => F a.2.1.val a.1.val))
    (e : ∀ x y, F (tag M x) (tag M y) ↔ f x = y) : IFun z f :=
  ⟨IPred.binaryTest z v hv F h e⟩

theorem IFun.id (z : ZFModel M) (X : Type) [GameData M X] : IFun z (fun x : X => x) :=
  IFun.test z _ [] (by simp) Eq (Reads.eq (here _).lift (here _)) fun _ _ => tag_inj.eq_iff

theorem IFun.const (z : ZFModel M) (X : Type) [GameData M X] (y : Y) :
    IFun z (fun _ : X => y) :=
  IFun.test z _ [tag M y] (by simp [tag_mem z]) (fun _ b => tag M y = b)
    ((param (v:=[tag M y]) (tag_mem z y) 0 (by simp) rfl).lift.lift.lift.eq (here _))
    fun _ _ => tag_inj.eq_iff

theorem IFun.fst (z : ZFModel M) (X Y : Type) [GameData M X] [GameData M Y] :
    IFun z (fun p : X × Y => p.1) := by
  apply IFun.test z _ [] (by simp) (fun t x => ∃ y ∈ M, t = pair x y)
  · let C := root M []
    apply existsIn
    exact C.more.here.lift.lift.eq (C.more.more.here.lift.opair C.more.more.more.here z)
  rintro ⟨x,y⟩ a
  exact ⟨fun ⟨_,_,e⟩ => tag_inj (pair_injective e).1,fun h =>
    ⟨_,tag_mem z y,congrArg (fun b => pair (tag M b) (tag M y)) h⟩⟩

theorem IFun.snd (z : ZFModel M) (X Y : Type) [GameData M X] [GameData M Y] :
    IFun z (fun p : X × Y => p.2) := by
  apply IFun.test z _ [] (by simp) (fun t y => ∃ x ∈ M, t = pair x y)
  · let C := root M []
    apply existsIn
    exact C.more.here.lift.lift.eq (C.more.more.more.here.opair C.more.more.here.lift z)
  rintro ⟨x,y⟩ b
  exact ⟨fun ⟨_,_,e⟩ => tag_inj (pair_injective e).2,fun h =>
    ⟨_,tag_mem z x,congrArg (fun a => pair (tag M x) (tag M a)) h⟩⟩

def table (M : Z) {X Y : Type} [GameData M X] [GameData M Y] (f : X → Y) :=
  pool M (fun p : X × Y => f p.1 = p.2)

theorem IFun.mem (a : IFun z f) : table M f ∈ M := a.rel.mem

theorem table_eq {x : X} {b : Z} :
    pair (tag M x) b ∈ table M f ↔ tag M (f x) = b := by
  constructor
  · intro h
    obtain ⟨⟨⟨u,v⟩,p⟩,r⟩ := mem_range.mp h
    change pair (tag M u) (tag M v) = pair (tag M x) b at r
    obtain ⟨d,l⟩ := pair_injective r
    obtain rfl := tag_inj d
    exact (congrArg (tag M) (show f u = v from p)).trans l
  · rintro rfl; exact in_rel.mpr rfl

theorem IFun.comp {h : Y → W} (b : IFun z h) (a : IFun z f) : IFun z (fun i => h (f i)) := by
  let v := [table M f,table M h]
  apply IFun.test z _ v (by simp [v,a.mem,b.mem]) (fun x y =>
    ∃ t ∈ M, pair x t ∈ table M f ∧ pair t y ∈ table M h)
  · let C := root M v
    apply existsIn
    exact ((C.more.here.lift.lift.opair C.more.more.more.here z).mem
      (param (v:=v) a.mem 0 (by simp [v]) rfl).lift.lift.lift.lift).conj
      ((C.more.more.more.here.opair C.more.more.here.lift z).mem
        (param (v:=v) b.mem 1 (by simp [v]) rfl).lift.lift.lift.lift)
  intro x y
  constructor
  · rintro ⟨t,_,e,r⟩
    obtain rfl := table_eq.mp e
    exact tag_inj (table_eq.mp r)
  · rintro rfl
    exact ⟨_,tag_mem z _,table_eq.mpr rfl,table_eq.mpr rfl⟩

theorem IPred.pull {T : Y → Prop} (b : IPred z T) (a : IFun z f) :
    IPred z (fun x => T (f x)) := by
  let v := [table M f,pool M T]
  apply IPred.of_test z v (by simp [v,a.mem,b.mem]) (fun x =>
    ∃ t ∈ M, pair x t ∈ table M f ∧ t ∈ pool M T)
  · let C := root M v
    apply existsIn
    exact ((C.here.lift.opair C.more.here z).mem
      (param (v:=v) a.mem 0 (by simp [v]) rfl).lift.lift).conj
      (C.more.here.mem (param (v:=v) b.mem 1 (by simp [v]) rfl).lift.lift)
  intro x
  constructor
  · rintro ⟨t,_,e,r⟩
    obtain rfl := table_eq.mp e
    exact in_pool.mp r
  · exact fun h => ⟨_,tag_mem z _,table_eq.mpr rfl,in_pool.mpr h⟩

theorem IFun.zip (a : IFun z f) (b : IFun z g) : IFun z (fun x => (f x,g x)) := by
  let v := [table M f,table M g]
  apply IFun.test z _ v (by simp [v,a.mem,b.mem]) (fun x y =>
    ∃ s ∈ M, ∃ t ∈ M, pair x s ∈ table M f ∧ pair x t ∈ table M g ∧ y = pair s t)
  · let C := root M v
    let D := C.more.more.more
    apply existsIn
    apply existsIn
    exact ((C.more.here.lift.lift.lift.opair D.here.lift z).mem
      (param (v:=v) a.mem 0 (by simp [v]) rfl).lift.lift.lift.lift.lift).conj
      (((C.more.here.lift.lift.lift.opair D.more.here z).mem
        (param (v:=v) b.mem 1 (by simp [v]) rfl).lift.lift.lift.lift.lift).conj
      (C.more.more.here.lift.lift.eq (D.here.lift.opair D.more.here z)))
  intro x y
  constructor
  · rintro ⟨s,_,t,_,e,r,p⟩
    obtain rfl := table_eq.mp e
    obtain rfl := table_eq.mp r
    exact tag_inj (M:=M) p.symm
  · rintro rfl
    exact ⟨_,tag_mem z _,_,tag_mem z _,table_eq.mpr rfl,table_eq.mpr rfl,rfl⟩

theorem IFun.equal {h : X → Y} (a : IFun z f) (b : IFun z h) :
    IPred z (fun x => f x = h x) := (IFun.id z Y).rel.pull (a.zip b)

theorem IFun.up (a : IFun z f) (W : Type) [GameData M W] :
    IFun z (fun p : X × W => f p.1) := a.comp (IFun.fst z X W)

theorem IPred.up (a : IPred z P) (W : Type) [GameData M W] :
    IPred z (fun p : X × W => P p.1) := a.pull (IFun.fst z X W)

theorem IFun.cond {h : X → Y} [DecidablePred P] (p : IPred z P) (a : IFun z f)
    (b : IFun z h) : IFun z (fun x => if P x then f x else h x) := by
  constructor
  exact (((p.up Y).and a.rel).or ((p.not.up Y).and b.rel)).congr fun t => by
    split <;> simp_all

end IU821Internal

