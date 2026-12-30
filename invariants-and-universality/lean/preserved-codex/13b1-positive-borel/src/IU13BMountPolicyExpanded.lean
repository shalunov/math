import IU13BMountPolicyPrepare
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

def Expansion (ι : Inclusion M 𝓔) (q : Ground M δ W Clock) (F ii V f : 𝓔.obj) :=
  Nice 𝓔 (ι.j Clock) (ι.j q.book.H) (ι.j q.positions) (ι.j q.book.Length)
    (ι.j q.book.Moves) (ι.j q.keys) (ι.j q.posts) (ι.j q.inputs) (ι.j q.raw)
    (ι.j q.book.A) (ι.j q.typ) (ι.j q.act) (ι.j (M.ordered M.empty M.empty))
    (ι.j (M.app W δ)) F ii V f

def Track (ι : Inclusion M 𝓔) (q : Ground M δ W Clock) (ii G p : 𝓔.obj) :=
  Trace 𝓔 𝓔.omega 𝓔.empty 𝓔.two (ι.j Clock) (ι.j q.positions) (ι.j q.book.Length) ii
    (ι.j q.typ) (ι.j q.raw) (ι.j q.act) (ι.j (M.ordered M.empty M.empty)) G p

def ExpandedLive (ι : Inclusion M 𝓔) (q : Ground M δ W Clock) (Γ S : M.obj) (F : 𝓔.obj) :=
  ∃ ii V f G p u, Expansion ι q F ii V f ∧ Track ι q ii G p ∧
    Current.Every 𝓔 (ι.j Γ) (ι.j S) p u

theorem Ground.expand (ι : Inclusion M 𝓔) {F : 𝓔.obj}
    (fm : 𝓔.Map F 𝓔.omega (ι.j (M.app W δ))) (fs : 𝓔.Onto F 𝓔.omega (ι.j (M.app W δ))) :
    ∃ ii V f, Expansion ι q F ii V f ∧ LeadCausal 𝓔 f := by
  obtain ⟨ii,V,f,e⟩ := (q.stable.lift ι).nice (q.allowed.up ι) fm fs
  exact ⟨ii,V,f,e,e.strategy⟩

theorem Expansion.live {F ii V f : 𝓔.obj}
    (e₀ : Expansion ι q F ii V f) (l₀ : Current.Live 𝓔 (ι.j Clock) (ι.j Γ) (ι.j S) f) :
    ExpandedLive ι q Γ S F := by
  obtain ⟨G,p,_,u,t,_,_,live⟩ := Nice.for_live e₀ l₀
  exact ⟨ii,V,f,G,p,u,e₀,t,live⟩

theorem same_extension {𝒢 : Set M.obj} (g : Generic (levyOrder M δ) 𝒢)
    (inc : Inaccessible M δ) (lev : levels M δ W)
    (orig : Current.Dual M δ κ Clock Γ B Z Y)
    (left right : Ground M δ W Clock) :
    let P := levyPresentation M δ
    let E := extension P g
    let e := checkInclusion P g
    ∃ F : E.obj, Available e δ W F ∧
      (ExpandedLive e left Γ Z F ∨ ExpandedLive e right Γ Y F) := by
  intro P E e
  obtain ⟨ρ,rm,_,onto⟩ := IU13B2.Dyadic.InternalTree.Loom.inaccessible_rank_enumeration inc lev
  obtain ⟨F,fm,fs,_,av⟩ := all_offers inc lev rm onto g
  obtain ⟨_,_,l,a,lc⟩ := left.expand e fm fs
  obtain ⟨_,_,r,b,rc⟩ := right.expand e fm fs
  exact ⟨F,av,(orig.collapse g l r lc rc).imp (Expansion.live left a) (Expansion.live right b)⟩

end Policies
end Arena
end IU13B1.Neeman
