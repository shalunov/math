import MartinLR.Transfer.Order

/-! First minimization. Before selecting x one code suffices for all
admissible tapes and all witnesses. The random first row is an actual
one-row minimum both over x and over each attaining join. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


namespace Pool
open RR.Internal.Joint (JointOpen universal)
variable {G : FirstJump.AttainmentInternal.Graph M} {o : BitOrder M}
variable {x r a b t : Real M} {E : Real M → Prop}

def Marked (o : BitOrder M) (G : FirstJump.AttainmentInternal.Graph M)
    (x r a t : Real M) :=
  Least (fun b => ∃ s, G x r (join b s)) a ∧
  o.Minimum (fun s => G x r (join a s)) t ∧ MartinLof (join x r) (join a t)

def Whole (G : FirstJump.AttainmentInternal.Graph M) (x w : Real M) :=
  G x (evenPart w) (oddPart w) ∧ ¬JointOpen x 0 (evenPart w)

def Suffix (G : FirstJump.AttainmentInternal.Graph M) (x a r t : Real M) :=
  G x r (join a t) ∧ ¬JointOpen x 0 r

def Domain (S : Real M → Real M → Prop) (r : Real M) := ∃ t, S r t

def JointClass (x : Real M) (S : Real M → Real M → Prop) :=
  PathClass x (fun w => S (evenPart w) (oddPart w))

theorem domain_class {S : Real M → Real M → Prop} (d : JointClass x S) :
    PathClass x (Domain S) := by
  unfold JointClass at d
  unfold Domain; simpa only [even_join,odd_join] using d.proj

theorem section_class {S : Real M → Real M → Prop} (d : JointClass x S) (r : Real M) :
    PathClass (join x r) (S r) := by
  unfold JointClass at d
  let f := PathClass.Map.fixed (join_r x r)
  simpa only [even_join,odd_join] using
    (d.weaken (join_l x r)).pre (f.pair (PathClass.Map.input _))

theorem above_code (d : InModel G) (c : Compact G) :
    ∃ b, ∀ x, TLe b x → PathClass x (Whole G x) := by
  let H := fun x (_ : Real M) w => Whole G x w
  have v : InModel H := fun x _ w => activeD d x (evenD w) (oddD w)
  have q : Compact H := by
    intro x _ w u
    apply activeC c
    intro n
    obtain ⟨b,_,z,t,h,_,e⟩ := u (ev n)
    obtain ⟨l,k⟩ := split_agree e
    exact ⟨b,_,_,t,h.mono (leP _ _),l,k⟩
  obtain ⟨B,t⟩ := make_code v
  exact ⟨B,fun x h => section_tree t q h (TLe.refl x) (TLe.refl x)⟩

def FirstRows (G : FirstJump.AttainmentInternal.Graph M) (x a : Real M) :=
  ∃ r t, Suffix G x a r t

theorem first_closed (d : PathClass x (Whole G x)) : PathClass x (FirstRows G x) := by
  let f := PathClass.Map.input x
  have v := d.pre (f.right.left.pair (f.left.pair f.right.right))
  have g := v.proj
  have e : (fun a => ∃ w, Whole G x (join (evenPart (oddPart (join a w)))
      (join (evenPart (join a w)) (oddPart (oddPart (join a w)))))) = FirstRows G x := by
    funext a
    simp only [Whole,even_join,odd_join,FirstRows,Suffix]
    exact propext ⟨fun ⟨w,h⟩ => ⟨_,_,h⟩,
      fun ⟨s,t,h⟩ => ⟨join s t,by simpa only [even_join,odd_join] using h⟩⟩
  rw [← e]; exact g

theorem suffix_closed (d : PathClass x (Whole G x)) (a : Real M) :
    JointClass (join x a) (Suffix G x a) := by
  let f := PathClass.Map.input (join x a)
  have v := (d.weaken (join_l x a)).pre (f.left.pair
    ((PathClass.Map.fixed (join_r x a)).pair f.right))
  simpa only [Whole,even_join,odd_join,JointClass,Suffix] using v

theorem random_lower {X Y z : Real M} (l : TLe X Y) (g : MartinLof Y z) :
    MartinLof X z := fun _ _ v => g _ _ (Computes.trans l v)

theorem lex_min {a : Real M} (l : Least E a) (s : E b) : LexLE a b := by
  intro i h k
  exact (bit_cases _ _).resolve_left fun f =>
    nz (k.symm.trans (l.2 _ b s i (next _) h f))

theorem attain (h : Least (FirstRows G x) a) (d : Domain (Suffix G x a) r)
    (u : ∃ b t, Marked o G x r b t) :
    MartinLof (join x r) a ∧ MartinLof (join x a) r ∧
    ∃ t, Marked o G x r a t ∧ o.Minimum (Suffix G x a r) t ∧ MartinLof (join (join x a) r) t := by
  obtain ⟨s,v,l⟩ := d
  obtain ⟨b,t,k,f,g⟩ := u
  have m : Least (fun b => ∃ s, G x r (join b s)) a :=
    ⟨⟨s,v⟩,fun n w ⟨y,z⟩ => h.2 n w ⟨r,y,z,l⟩⟩
  have eq := k.unique m
  subst b
  obtain ⟨p,q⟩ := vanLambalgen.mp g
  obtain ⟨_,_,_,_,_,_,avoid⟩ := RR.Internal.Joint.universal x
  have ur : MartinLof x r := avoid _ _ l
  have le : TLe (join (join x a) r) (join (join x r) a) :=
    join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
      ((join_r _ _).trans (join_l _ _))
  exact ⟨p,swap_random ur p,t,⟨k,f,g⟩,⟨⟨f.1,l⟩,fun y h => f.2 y h.1⟩,random_lower le q⟩

theorem section_min (d : PathClass x (Whole G x)) (h : Least (FirstRows G x) a)
    (v : Domain (Suffix G x a) r) (p : MartinLof (join x r) a) :
    RandomMinimum (join x r) a := by
  let R := fun b => ∃ t, Suffix G x b r t
  have w : PathClass (join x r) R := by
    have q := (d.weaken (join_l x r)).pre
      ((PathClass.Map.fixed (join_r x r)).pair (PathClass.Map.input _))
    simpa only [Whole,even_join,odd_join,R,Suffix] using q.proj
  exact ⟨p,R,PathClass.iff_closed.mp w,v,fun b u => lex_min h ⟨r,u⟩⟩

/-- The order and family code precede x. Only the existence of individual
section marks is required, with no uniform algorithm for the marks. -/
theorem first_minimization (o : BitOrder M) (d : InModel G) (c : Compact G) :
    ∃ b, ∀ x, TLe b x → (∀ r, ∃ a t, Marked o G x r a t) →
      ∃ a, Least (FirstRows G x) a ∧ RandomMinimum x a ∧
        degree (join x a) = degree (jump x) ∧
        JointClass (join x a) (Suffix G x a) ∧ Positive (Domain (Suffix G x a)) ∧
        ∀ r, Domain (Suffix G x a) r →
          RandomMinimum (join x r) a ∧ MartinLof (join x a) r ∧
          degree (join (join x a) r) = degree (jump (join x r)) ∧
          ∃ t, Marked o G x r a t ∧ o.Minimum (Suffix G x a r) t ∧
            MartinLof (join (join x a) r) t := by
  obtain ⟨B,g⟩ := above_code d c
  refine ⟨B,fun x l u => ?_⟩
  have w := g x l
  have e := first_closed w
  obtain ⟨r,f⟩ := eligible x
  obtain ⟨a,t,h⟩ := u r
  obtain ⟨a,m⟩ := least_exists e.region e.closed ⟨a,r,t,h.2.1.1,f⟩
  obtain ⟨s,y⟩ := m.1
  have j := attain m y (u s)
  have q : RandomMinimum x a :=
    ⟨random_lower (join_l _ _) j.1,_,PathClass.iff_closed.mp e,m.1,fun _ => lex_min m⟩
  have k := suffix_closed w a
  refine ⟨a,m,q,q.jump,k,(domain_class k).positive y j.2.1,fun z v => ?_⟩
  obtain ⟨p,b,H⟩ := attain m v (u z)
  have t := section_min w m v p
  refine ⟨t,b,Eq.trans ((degree_eq _ _).mpr ?_) t.jump,H⟩
  exact ⟨join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
    ((join_r _ _).trans (join_l _ _)),
    join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
    ((join_r _ _).trans (join_l _ _))⟩

end Pool
end MartinLR.Transfer

