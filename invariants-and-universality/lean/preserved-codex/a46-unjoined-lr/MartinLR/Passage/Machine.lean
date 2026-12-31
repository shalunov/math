import MartinLR.Passage.Reader
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {Z f r : Real M} {F : Real M → M.obj} {H : Reports M}

theorem witnessPC (e : N M) (u : Computes (bit X) a) (v : Computes (bit X) b)
    (w : Computes (bit X) c) :
    Check (bit X) (fun i => witnessAt X e (a i) (b i) (c i)) :=
  (Check.lt w v).both ((levelPC u w).both
    (checkSome (T:=fun i t => IU8114.Finite.Verified X t ∧ IU8114.Finite.Row t e (a i) (c i))
      ((IU8114.Finite.verifiedPC X ident.right).both
        (IU8114.Finite.rowPC ident.right (kon e) (u.ap ident.left) (w.ap ident.left))) v))

theorem returnsPC (e : N M) (u : Computes (bit X) a) (v : Computes (bit X) b) :
    Check (bit X) (fun i => returnsBy X e (a i) (b i)) := by
  apply (Check.le u v).both
  apply (checkSome (T:=fun i w => witnessAt X e (a i) (b i) w)
    (witnessPC e (u.ap ident.left) (v.ap ident.left) ident.right) v).congr
  exact fun _ => ⟨fun ⟨w,_,g⟩ => ⟨w,g⟩,fun ⟨w,g⟩ => ⟨w,g.1,g⟩⟩

theorem success (h : IU8114.Finite.Implements X e (Cyl Y)) (n : N M) :
    ∃ t, returnsBy X e n t := by
  obtain ⟨v,s,r⟩ := h.gives n
  refine ⟨S (plus n (plus (Cyl Y n) v)),ll (leP _ _) (.inr (next _)),Cyl Y n,
    ltS.mpr (ll (leP _ _) (leQ _ _)),⟨Y,rfl⟩,v,ltS.mpr (ll (leQ _ _) (leQ _ _)),s,r⟩

theorem firstWord_eq (h : IU8114.Finite.Implements X e (Cyl Y)) (n : N M) :
    firstWord X e n = Cyl Y n := by
  obtain ⟨v,_,s,r⟩ := (word_spec (success h n)).1.2.2
  exact (h.read s r).symm

theorem timePC (h : IU8114.Finite.Implements X e (Cyl Y)) :
    Computes (bit X) (firstTime X e) := by
  have q := returnsPC (X:=X) e ident.left ident.right
  unfold Check at q
  apply Computes.search q
  intro i
  simp only [lo_cp,hi_cp,Ne,zero_test]
  exact time_spec (success h i)

theorem wordPC (h : IU8114.Finite.Implements X e (Cyl Y)) :
    Computes (bit X) (Cyl Y) := by
  refine Computes.cong (a:=firstWord X e) ?_ (firstWord_eq h)
  have q := witnessPC e ident.left ((timePC h).ap ident.left) ident.right
  unfold Check at q
  apply Computes.search q
  intro i
  simp only [lo_cp,hi_cp,Ne,zero_test]
  exact word_spec (success h i)

theorem readTLe (h : IU8114.Finite.Implements X e (Cyl Y)) : TLe Y X :=
  (((wordPC h).ap ident.succ).look ident).cong fun i => look_tab (bitIn Y) (next i)

theorem prefixProgram (h : TLe Y X) : ∃ e, IU8114.Finite.Implements X e (Cyl Y) :=
  IU8114.Finite.compile (Computes.tab (r:=fun _ => bit Y) ident (Computes.ap h ident.right))

end MartinLR.Weighted
