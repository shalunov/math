import CohenCut.Formulas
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

theorem Letters.cylinder (u : Letters U₀ X) (w : Computes (Null M) α) :
    Arith U₀ (fun r i => InCyl (X r i) (α i)) := by
  unfold InCyl
  apply Arith.allN
  apply (Arith.test (Check.lt ident.right (w.ap ident.left).left)).imp
  exact ((u.pre ident.left).equal ident.right (samplePC (w.ap ident.left) ident.right)).congr
    (fun _ _ => by rw [sample_bit])

theorem Letters.verify (u : Letters U₀ X) (t : Computes (Null M) α) :
    Arith U₀ (fun r i => Verified (X r i) (α i)) := by
  apply Arith.congr (P₀:=fun r i => ∃ w, lo w = lo (α i) ∧ InCyl (X r i) w ∧
    Verified (sample w) (α i))
  · apply Arith.exN
    exact (Arith.test (Check.eq ident.right.left (t.ap ident.left).left)).both
      (((u.pre ident.left).cylinder ident.right).both
        (Arith.test (sampleVerified ident.right (t.ap ident.left))))
  intro r i
  constructor
  · rintro ⟨w,l,h,v⟩
    have a := (sample_mem w).same h
    rw [l] at a
    exact verified_local a v
  exact fun h => ⟨Cyl _ _,lo_tab _ _,own _ _,verified_local (sample_agrees _ _) h⟩

theorem Letters.evaluation (u : Letters U₀ X) (e : Computes (Null M) α)
    (i : Computes (Null M) β) (v : Computes (Null M) γ) :
    Arith U₀ (fun r z => Out (X r z) (α z) (β z) (γ z)) := by
  unfold Out
  apply Arith.exN
  exact ((u.pre ident.left).verify ident.right).both (Arith.test
    (rowPC ident.right (e.ap ident.left) (i.ap ident.left) (v.ap ident.left)))

theorem read_one (x : Real M) (p i : N M) :
    bit (Program.readout x p) i = 1 ↔ Out x p i 1 := by
  have d : Inside (fun j => if Out x p j 1 then (1 : N M) else 0) :=
    graph_exists (Num.cond (Program.evalD (RV.const x) (Num.const p) (Num.norm (IU823FO.V.root M))
      (Num.const _)) (Num.const _) (Num.const _))
  rw [Program.readout,d.bit_tape]
  by_cases h : Out x p i 1 <;> simp [h,Ne.symm nz]

theorem Letters.read (u : Letters U₀ X) (e : Computes (Null M) α) :
    Letters U₀ (fun r i => Program.readout (X r i) (α i)) := by
  intro a b p q
  exact ((u.pre p).evaluation (e.ap p) q (kon 1)).congr fun _ _ => (read_one _ _ _).symm

theorem Letters.halts (u : Letters U₀ X) (g : Computes (Null M) α) :
    Arith U₀ (fun r i => Halts (X r i) (α i)) := by
  unfold Halts
  apply Arith.exN
  have p := g.ap ident.left
  exact ((u.pre ident.left).verify ident.right.left).both (Arith.test
    (rowPC ident.right.left p.left (p.right.pair ident.right.right) (kon 0)))

theorem Letters.jumped (u : Letters U₀ X) : Letters U₀ (fun r i => jump (X r i)) :=
  fun _ _ a b => ((u.pre a).halts b).congr fun _ _ => (jump_spec _ _).symm

theorem Letters.runs (u : Letters U₀ X) (v : Letters U₀ Y) (e : Computes (Null M) α) :
    Arith U₀ (fun r i => LeastPredecessor.Internal.Runs (α i) (X r i) (Y r i)) := by
  unfold LeastPredecessor.Internal.Runs Implements
  apply Arith.allN
  apply Arith.allN
  exact ((u.pre ident.left.left).evaluation (e.ap ident.left.left) ident.left.right ident.right).iff
    ((v.pre ident.left.left).equal ident.left.right ident.right)

theorem of_runs (p : LeastPredecessor.Internal.Runs e x y) : TLe y x := by
  let F (i w : N M) := Verified x (lo w) ∧ Row (lo w) e i (hi w)
  have q : Check (bit x) (fun i => F (lo i) (hi i)) :=
    (varyingVerified (Digits.fixed (TLe.refl x)) ident.right.left).both
      (rowPC ident.right.left (kon e) ident.left ident.right.right)
  have a (i) : ∃ w, F i w := by
    obtain ⟨t,h,v⟩ := Implements.gives p i
    exact ⟨cp t (bit y i),by simp only [F,lo_cp,hi_cp]; exact ⟨h,v⟩⟩
  obtain ⟨f,h,v⟩ := choose_check (P:=F) q a
  exact h.right.cong fun i => (Implements.read p (v i).1 (v i).2).symm

theorem Letters.le (u : Letters U₀ X) (v : Letters U₀ Y) :
    Arith U₀ (fun r i => TLe (Y r i) (X r i)) := by
  apply Arith.congr (P₀:=fun r i => ∃ e, LeastPredecessor.Internal.Runs e (X r i) (Y r i))
  · apply Arith.exN
    exact (u.pre ident.left).runs (v.pre ident.left) ident.right
  exact fun _ _ => ⟨fun ⟨_,p⟩ => of_runs p,program_of_le⟩

end CohenCut
