import MartinLR.Transfer.Reader

/-! A partial program may give at most one answer stage per length.
Whenever it does so sufficiently late, it beats the settling time of
the universal minimum at that length. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Settling
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

variable {P : N M → N M → Prop}

def output (X : Real M) (P : N M → N M → Prop) (z : N M) :=
  if S (lo z)<lo (hi z) ∧ P (lo (hi z)) (hi (hi z)) then
    cp 1 (Cyl (sample (reader X (hi (hi z)))) (lo (hi z))) else 0

theorem outputPC (a : TLe X O) (p : Check (bit O) (fun t => P (lo t) (hi t))) :
    Computes (bit O) (output X P) := by
  have r := Computes.trans a (selfPC X)
  apply ((((Check.lt ident.left.succ ident.right.left).both (p.pre ident.right)).choose
    ((kon 1).pair (Joint.prefix_check (r.ap ident.right.right) ident.right.left))
    (kon 0))).cong
  intro t
  by_cases w : S (lo t)<lo (hi t) ∧ P (lo (hi t)) (hi (hi t)) <;> simp [w,output]

theorem emitted (a : Enumerates (output X P) U) (j w : N M) :
    Mark U j w ↔ ∃ n s, S j<n ∧ P n s ∧ w=Cyl (sample (reader X s)) n := by
  rw [a]
  simp only [output,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,v⟩
    split at v
    · rename_i l
      exact ⟨_,_,l.1,l.2,(cp_inj v).2.symm⟩
    exact (tagged_ne _ v).elim
  rintro ⟨n,s,l,g,rfl⟩
  exact ⟨cp n s,by simp only [lo_cp,hi_cp,ite_eq_left (And.intro l g)]⟩

theorem sparse (a : Enumerates (output X P) U)
    (p : ∀ n s t, P n s → P n t → s=t) : Sparse U := by
  constructor
  · intro j w h
    obtain ⟨n,s,l,_,rfl⟩ := (emitted a j w).mp h
    rwa [Cyl,lo_tab]
  intro j w v h u e
  obtain ⟨n,s,_,l,rfl⟩ := (emitted a j w).mp h
  obtain ⟨n',s',_,l',rfl⟩ := (emitted a j v).mp u
  rw [Cyl,Cyl,lo_tab,lo_tab] at e
  subst n'
  rw [p _ _ _ l l']

theorem early (a : TLe X O) (p : Check (bit O) (fun t => P (lo t) (hi t)))
    (once : ∀ n s t, P n s → P n t → s=t) (h : MartinLof O m) :
    ∃ j, ∀ n s, j≤n → P n s → rough X n s ≠ rank m n := by
  obtain ⟨U,u⟩ := represents (outputPC a p).1
  obtain ⟨j,b⟩ := h _ _ (outputPC a p) u (sparse u once).budget
  refine ⟨S (S j),fun n s l q e => b ⟨_,(emitted u j _).mpr ⟨n,s,Sle.mp l,q,rfl⟩,?_⟩⟩
  rw [cyl_eq (rank_eq_agree e)]
  exact own _ _

/-- The stage cutoff can be chosen independently of the program.
Only the index past which it works depends on the program. -/
theorem before_clock {k : Fn M} (a : TLe X O) (p : Check (bit O) (fun t => P (lo t) (hi t)))
    (once : ∀ n s t, P n s → P n t → s=t) (h : MartinLof O m) (y : Minimum X m)
    (l : ∀ n, n≤k n) (est : ∃ b, ∀ n, b≤n → rough X n (k n)=rank m n) :
    ∃ j, ∀ n s, j≤n → P n s → s<k n := by
  obtain ⟨b,c⟩ := est
  obtain ⟨j,r⟩ := early a p once h
  refine ⟨plus b j,fun n s u t => (total _ _).resolve_left fun z => r _ _ (ll (leQ _ _) u) t ?_⟩
  exact anti (rank_before (ll (l n) z) ((best X s).le (fun g => y.1 (stage_open _ g))))
    (ll (.inl (c _ (ll (leP _ _) u)).symm) (grows X (l n) z))

end Settling
end MartinLR.Transfer

