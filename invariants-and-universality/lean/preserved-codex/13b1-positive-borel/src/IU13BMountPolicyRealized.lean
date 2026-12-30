import IU13BMountPolicyNode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable (q : Ground M δ W Clock)

open IU13B1.RankClock
variable {Rank Sats Lang Codes θ α β ν : M.obj}

def Slots (M : ZFCModel.{0}) (zero S v k α g : M.obj) :=
  M.atPair g zero S ∧
  (∀ j a, M.mem j k → M.atPair v j a →
    ∃ i y, i = M.succ j ∧ y = M.ordered j a ∧ M.atPair g i y) ∧
    ∃ i, i = M.succ k ∧ M.atPair g i α

theorem slots_iff : Slots M M.empty S V k α g ↔ NativeRule6Tuple M S V k α g := by
  constructor
  · rintro ⟨s,r,_,rfl,b⟩
    refine ⟨s,?_,b⟩
    intro j a jk p
    obtain ⟨_,_,rfl,rfl,t⟩ := r _ _ jk p
    exact t
  exact fun h => ⟨h.1,fun _ _ u w => ⟨_,_,rfl,rfl,h.2.1 _ _ u w⟩,_,rfl,h.2.2⟩

def Realized (M : ZFCModel.{0}) (zero Ω Rank Sats Lang Payload S k v u α : M.obj) :=
  ∃ ν U Sat C B g,
    ν = M.succ α ∧
    M.atPair Rank ν U ∧ M.atPair Sats ν Sat ∧ M.atPair Lang u C ∧ M.atPair Payload u B ∧
    M.Map g Ω U ∧ Slots M zero S v k α g ∧
    ∀ c, M.mem c B ↔ M.mem c C ∧ M.atPair Sat c g

def Entry (M : ZFCModel.{0}) (zero Ω Rank Sats Lang Payload S Γ Length Lens Prev α z : M.obj) :=
  ∃ h v j m k u, z = M.ordered h v ∧ M.mem j Ω ∧ m = M.succ j ∧
    M.atPair Length h m ∧ (∃ l, M.atPair Lens h l ∧ M.atPair l j k) ∧
    M.atPair Prev h u ∧ M.mem k Ω ∧ M.Map v k Γ ∧ Realized M zero Ω Rank Sats Lang Payload S k v u α

theorem Ground.entries (Rank Sats Lang S Γ θ : M.obj) :
    ∃ R, ∀ α z, M.mem α θ → (M.atPair R α z ↔ ∃ h v, z = M.ordered h v ∧ M.mem h q.book.H ∧
      Entry M M.empty M.omega Rank Sats Lang q.payload S Γ q.book.Length q.book.Lens q.book.Prev α z) := by
  obtain ⟨Y,w⟩ := Rule5.history_finite_words M Γ
  obtain ⟨P,p⟩ := M.cartesian q.book.H Y
  obtain ⟨R,r⟩ := M.relate θ P (push M.omega (push Rank (push Sats (push Lang (push q.payload
    (push S (push Γ (push q.book.Length (push q.book.Lens (push q.book.Prev (M.env M.empty)))))))))))
    (fun a => Entry M (a 12) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 0) (a 1))
    (by unfold Entry Realized Slots; sets16410)
  change M.Rel θ P R (Entry M M.empty M.omega Rank Sats Lang q.payload S Γ q.book.Length q.book.Lens q.book.Prev) at r
  refine ⟨R,?_⟩
  intro α z ad
  constructor
  · intro az
    obtain ⟨_,_,_,zp,e⟩ := r.1 _ az
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨h,v,hh,_,eq⟩ := (p _).mp zp
    exact ⟨h,v,eq,hh,(r.2 _ _ ad zp).mp az⟩
  rintro ⟨h,v,rfl,hh,u⟩
  have cells : M.mem (M.ordered h v) P := by
    obtain ⟨_,_,_,_,_,_,e,_,_,_,_,_,kw,vm,_⟩ := u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact (p _).mpr ⟨_,_,hh,(w _).mpr ⟨_,kw,vm⟩,rfl⟩
  exact (r.2 _ _ ad cells).mpr u

end Policies
end Arena
end IU13B1.Neeman
