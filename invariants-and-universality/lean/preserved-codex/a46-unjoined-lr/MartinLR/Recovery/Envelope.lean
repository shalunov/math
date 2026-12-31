import MartinLR.Recovery.Ties
import MartinLR.Recovery.Positive
import MartinLR.Recovery.Basis
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart RR.Internal.Consumer
variable {B : Real M} {H : Real M → Prop} {R : Real M → Real M → Prop}

/-- The binary relation R compares whole arrays, not their interleaving. -/
def Least (R : Real M → Real M → Prop) (P : Real M → Prop) (m : Real M) :=
  P m ∧ ∀ z, P z → R m z

def MarkAt (R : Real M → Real M → Prop) (x m : Real M) :=
  MartinLof x m ∧ ∃ P, EffectivelyClosed x P ∧ Least R P m

def Fiber (H : Real M → Prop) (v m : Real M) := H (join v m)

def Allowed (b B a : Real M) := Names B a ∧ K b (Names B) (evenPart a)

/-- The witness c is quantified separately for each shift. -/
def Envelope (b B : Real M) (H : Real M → Prop) (m : Real M) :=
  ∃ a, Allowed b B a ∧ Fiber H (join b a) m

def Attains (b B c m : Real M) (H : Real M → Prop) (s : Real M) :=
  Outside (join b c) s ∧ ∃ a, Names B (join s a) ∧ Fiber H (join b (join s a)) m

theorem closed_envelope (d : TLe b x) (q : Scans x B) (u : EffectivelyClosed b H) :
    EffectivelyClosed x (Envelope b B H) := by
  let z := Reader.self x
  have a := closed_names q
  have l := ec_inter (ec_closedCode.mpr a) (z.even.pull
    (ec_closedCode.mpr (effective_projection d a)))
  have t := project_join (ec_inter (z.odd.pull l)
    (((Reader.fixed d).weave z.odd |>.weave z.even).pull (ec_mono u d)))
  simp only [id,even_join,odd_join] at t
  exact t

theorem closed_attainment (p : Coordinates B) (a : Names B c) (u : EffectivelyClosed b H) :
    EffectivelyClosed (join (join b c) m) (Attains b B c m H) := by
  let x := join (join b c) m
  let z := Reader.self x
  have q : TLe b x := (join_l _ _).trans (join_l _ _)
  have N := closed_names (name_scans p a ((join_r b c).trans (join_l _ m)))
  have w := project_join (ec_inter (ec_closedCode.mpr N)
    (((Reader.fixed q).weave z |>.weave (Reader.fixed (join_r _ m))).pull (ec_mono u q)))
  exact ec_inter ((Reader.fixed (join_l _ _)).avoid z) w

theorem allowed_canonical (p : Coordinates B) (a : Names B c)
    (v : Outside (join b c) s) : Allowed b B (canonical B s) :=
  ⟨canonical_name p s,c,a,by rw [canonical,even_join];exact v⟩

theorem envelope_ne (p : Coordinates B) (h : ∀ v, ∃ m, Fiber H v m) :
    ∃ m, Envelope b B H m := by
  obtain ⟨s,c,a,v⟩ := project_nonempty b (C:=Names B) ⟨_,canonical_name p b⟩
  obtain ⟨m,g⟩ := h (present b B s)
  exact ⟨m,_,allowed_canonical p a v,g⟩

theorem restrict_least (l : Least R (Envelope b B H) m) (a : Names B c)
    (p : Coordinates B) (h : Attains b B c m H s) :
    Regular B s ∧ Least R (Fiber H (present b B s)) m := by
  obtain ⟨v,z,h,t⟩ := h
  obtain ⟨r,e⟩ := name_at p a v h
  rw [e] at t
  exact ⟨r,t,fun _ q => l.2 _ ⟨_,allowed_canonical p a v,q⟩⟩

theorem attaining_name (p : Coordinates B) (l : Least R (Envelope b B H) m)
    (rv : ∀ v, TLe b v → Least R (Fiber H v) m → MartinLof v m) :
    ∃ c, Names B c ∧ MartinLof (join b c) m ∧
      ∃ r, Attains b B c m H r ∧ MartinLof (join (join b c) m) r := by
  obtain ⟨a,⟨g,k⟩,e⟩ := l.1
  have rand := rv (join b a) (join_l _ _) ⟨e,fun _ f => l.2 _ ⟨a,⟨g,k⟩,f⟩⟩
  let v := join b a
  have rle : TLe (evenPart a) v := by
    have t := (join_l (evenPart a) (oddPart a))
    rw [join_parts] at t
    exact t.trans (join_r _ _)
  have h := ec_inter (ec_closedCode.mpr (closed_names (name_scans p g (join_r b _))))
    (((Reader.fixed (join_l b a)).weave (Reader.self v)).avoid (Reader.fixed rle))
  obtain ⟨c,⟨w,u⟩,y⟩ := random_basis h k rand
  have o : Outside (join b c) (evenPart a) := u
  have t : MartinLof (join (join b c) (evenPart a)) m :=
    random_down (join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
      (rle.trans (join_l _ _))) y
  refine ⟨c,w,random_down (join_l _ _) t,evenPart a,⟨o,oddPart a,?_⟩,swap_random o.random t⟩
  rw [join_parts]
  exact ⟨g,e⟩

theorem common_mark (p : Coordinates B) (u : EffectivelyClosed b H)
    (l : Least R (Envelope b B H) m)
    (rv : ∀ v, TLe b v → Least R (Fiber H v) m → MartinLof v m) :
    AE (fun t => Regular B t ∧ MarkAt R (present b B t) m) ∧
    ∃ c, Names B c ∧ Positive (Attains b B c m H) := by
  obtain ⟨c,a,w,r,h,t⟩ := attaining_name p l rv
  refine ⟨((regular_ae p).both (random_adjoin w)).mono ?_,
    c,a,random_positive (closed_attainment p a u) h t⟩
  intro s z
  exact ⟨z.1,random_down (reads_shift p z.1 a) z.2,Envelope b B H,
    closed_envelope (join_l _ _) (name_scans p (canonical_name p s) (join_r _ _)) u,l⟩

end MartinLR.Recovery
