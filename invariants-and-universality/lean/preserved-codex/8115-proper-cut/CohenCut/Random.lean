import CohenCut.Arithmetic
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly
open Listing
variable {U₀ : Real M} {X Y : Real M → N M → Real M} {P₀ Q₀ : Real M → N M → Prop}
variable {α β γ δ : Fn M}

theorem Letters.joint (u : Letters U₀ X) (v : Letters U₀ Y) (g : Computes (Null M) γ) :
    Arith U₀ (fun r i => Joint.JointOpen (X r i) (γ i) (Y r i)) := by
  unfold Joint.JointOpen
  apply Arith.exN
  apply Arith.exN
  exact (Arith.test (Check.eq ident.left.right.left ident.right.left)).both
    (((u.pre ident.left.left).cylinder ident.left.right).both
      ((Arith.test (Joint.accept_check (O:=blank M) ident.left.right (g.ap ident.left.left)
        ident.right)).both ((v.pre ident.left.left).cylinder ident.right)))

theorem Letters.random (u : Letters U₀ X) (v : Letters U₀ Y) :
    Arith U₀ (fun r i => MartinLof (X r i) (Y r i)) := by
  apply Arith.congr (P₀:=fun r i => ¬∀ j, Joint.JointOpen (X r i) j (Y r i))
  · apply Arith.neg
    apply Arith.allN
    exact (u.pre ident.left).joint (v.pre ident.left) ident.right
  intro r i
  obtain ⟨_,_,_,_,_,h,_⟩ := Joint.universal (X r i)
  exact (h _).symm

/-- The tapes read by total programs can be substituted using the book's
padded readout, with valid totality checks retained on both outputs. -/
theorem arithmetic_failures (B G : Real M) :
    Arith (join B G) (fun r i => programBad B G i r) := by
  let T := join B G
  let X (r : Real M) (_ : N M) := join T r
  let Y (r : Real M) (p : N M) := Program.readout (X r p) (lo (hi (hi p)))
  let Z (r : Real M) (p : N M) := Program.readout (X r p) (hi (hi (hi p)))
  have a : Letters T X := (Letters.fixed (TLe.refl T)).join (Letters.input T)
  have b := Letters.fixed (join_l B G)
  have g := Letters.fixed (join_r B G)
  have y : Letters T Y := a.read ident.right.right.left
  have z : Letters T Z := a.read ident.right.right.right
  have j := y.jumped.jumped
  apply ((a.runs y ident.right.right.left).both ((a.runs z ident.right.right.right).both
    (((y.join z).runs b ident.left).both (((y.join z).runs g ident.right.left).both
      ((j.random z).both ((j.join b).le g).neg))))).congr
  intro r i
  constructor
  · exact fun h => ⟨_,_,h⟩
  rintro ⟨V,s,v,p,d,e,h,n⟩
  have vy : Y r i = V := Program.readout_exact v
  have sz : Z r i = s := Program.readout_exact p
  rw [vy,sz]
  exact ⟨v,p,d,e,h,n⟩

theorem exceptional_arithmetic (B G : Real M) :
    Arith (join B G) (fun r _ => exceptional B G r) :=
  Arith.exN (P:=fun r _ p => programBad B G p r) ((arithmetic_failures B G).pre ident.right)

def NullClass (T : Real M → Prop) :=
  ∃ E, Small E ∧ ∀ r, T r → AllOpen E r

/-- Avoidance of every arithmetic null class relative to any name. -/
def AR (Y r : Real M) :=
  ∀ y, degree y = degree Y → ∀ P, Arith y (fun z _ => P z) → NullClass P → ¬P r

def recovers (B G r : Real M) :=
  ∀ V s, TLe V (join (join B G) r) → TLe s (join (join B G) r) →
    MartinLof (jump (jump V)) s → TLe (join B G) (join V s) →
    TLe G (join (jump (jump V)) B)

theorem exceptional_iff (B G r : Real M) : exceptional B G r ↔ ¬recovers B G r := by
  constructor
  · rintro ⟨p,V,s,u,v,a,b,h,n⟩ k
    exact n (k V s (of_runs u) (of_runs v) h (join_le (of_runs a) (of_runs b)))
  intro n
  apply Classical.byContradiction
  intro f
  apply n
  intro V s a b h c
  apply Classical.byContradiction
  intro u
  obtain ⟨i,q⟩ := program_of_le a
  obtain ⟨j,z⟩ := program_of_le b
  obtain ⟨e,t⟩ := program_of_le ((join_l _ _).trans c)
  obtain ⟨d,m⟩ := program_of_le ((join_r _ _).trans c)
  apply f
  refine ⟨cp e (cp d (cp i j)),?_⟩
  simp only [programBad,lo_cp,hi_cp]
  exact ⟨V,s,q,z,t,m,h,u⟩

def conull (B G : Real M) := ∃ E, Small E ∧ ∀ r, ¬AllOpen E r → recovers B G r

theorem ar_recovers (h : conull B G) (d : degree (join B G) = degree y)
    (z : AR y r) : recovers B G r := by
  obtain ⟨E,u,v⟩ := h
  apply Classical.byContradiction
  intro n
  apply z _ d _ (exceptional_arithmetic B G) _ ((exceptional_iff _ _ _).mpr n)
  exact ⟨E,u,fun t a => not_not.mp fun p => (exceptional_iff _ _ _).mp a (v t p)⟩

end CohenCut
