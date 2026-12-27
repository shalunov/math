import IU4102AllHeightDiagram
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

structure AddressTrees (w a L W : V) : Prop where
  nats : omega w
  height : ord a
  ladders : ladder w a L
  spaced : SpacedLadders w a L
  words : PhysicalWordBijections w a L W

def SlotPermutation (w τ : V) : Prop := maps τ w w ∧ inj τ ∧ onto τ (el w)

structure SlotBank (w a U : V) : Prop where
  family : graph U (el a) (SlotPermutation w)

structure TreeAction (w a L W U : V) : Prop extends SlotBank w a U where
  parent : ∀ i j k l m n, rel U i k l → rel U j m n →
    (PhysicalParent w a L W i k j m ↔ PhysicalParent w a L W i l j n)

theorem SlotBank.defined (per : SlotBank w a U) (ia : i ∈ a) (kw : k ∈ w) :
    ∃ l, rel U i k l := by
  obtain ⟨τ,iτ⟩ := total per.family ia
  obtain ⟨l,kl⟩ := total (typed per.family iτ).2.1 kw
  exact ⟨l,τ,iτ,kl⟩

theorem SlotBank.ontoAt (per : SlotBank w a U) (ia : i ∈ a) (lw : l ∈ w) :
    ∃ k, rel U i k l := by
  obtain ⟨τ,iτ⟩ := total per.family ia
  obtain ⟨k,kl⟩ := (typed per.family iτ).2.2.2 l lw
  exact ⟨k,τ,iτ,kl⟩

theorem SlotBank.types (per : SlotBank w a U) (kl : rel U i k l) :
    i ∈ a ∧ k ∈ w ∧ l ∈ w := by
  obtain ⟨τ,iτ,tkl⟩ := kl
  exact ⟨(typed per.family iτ).1,typed (typed per.family iτ).2.1 tkl⟩

theorem SlotBank.single (per : SlotBank w a U) (kl : rel U i k l) (km : rel U i k m) :
    l = m := by
  obtain ⟨τ,iτ,tkl⟩ := kl
  obtain ⟨σ,iσ,skm⟩ := km
  have eq := unique per.family iσ iτ
  subst σ
  exact unique (typed per.family iτ).2.1 tkl skm

theorem SlotBank.distinct (per : SlotBank w a U) (kl : rel U i k l) (ml : rel U i m l) :
    k = m := by
  obtain ⟨τ,iτ,tkl⟩ := kl
  obtain ⟨σ,iσ,sml⟩ := ml
  have eq := unique per.family iσ iτ
  subst σ
  exact (typed per.family iτ).2.2.1 k m l tkl sml

def SlotReverse (w U i τ : V) : Prop :=
  maps τ w w ∧ ∀ l k, val τ l k ↔ rel U i k l

def slotReverseF (w U i τ : Nat) : F :=
  both (mapsF τ w w) (.all (.all (iffF (valF (τ+2) 1 0) (relF (U+2) (i+2) 0 1))))

theorem slotReverseS (s : Nat → V) (w U i τ : Nat) :
    sat (slotReverseF w U i τ) s ↔
      SlotReverse (s w) (s U) (s i) (s τ) := by
  simp only [slotReverseF,SlotReverse,andS,mapsS,sat,iffS,valS,relS,push]

theorem TreeAction.inverse (H : ZF V) (per : TreeAction w a L W U) :
    ∃ U', TreeAction w a L W U' ∧ ∀ i l k, rel U' i l k ↔ rel U i k l := by
  obtain ⟨U',gu,read⟩ := codedGraph (A := el a) (T := SlotPermutation w) H
    ⟨a,fun _ => Iff.rfl⟩ (SlotReverse w U) (slotReverseF 2 3 1 0)
    (push w fun _ => U) (by intros; simp only [slotReverseS,push])
    (by
      intro i ia
      obtain ⟨τ,gτ,eτ⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
        (fun l k => rel U i k l) (relF 2 3 0 1) (push U fun _ => i)
        (by intros; simp only [relS,push]) (by
          intro l lw
          obtain ⟨k,kl⟩ := per.ontoAt ia lw
          exact ⟨k,(per.types kl).2.1,fun t =>
            ⟨fun tl => per.distinct tl kl,fun eq => eq.symm ▸ kl⟩⟩)
      have e (l k : V) : val τ l k ↔ rel U i k l :=
        (eτ l k).trans (and_iff_right_of_imp fun kl => (per.types kl).2.2)
      refine ⟨τ,⟨gτ,fun l m k lk mk => per.single ((e l k).mp lk) ((e m k).mp mk),?_⟩,
        fun σ => ⟨fun h => graphValUnique H h.1 gτ fun l k =>
          (h.2 l k).trans (e l k).symm,fun eq => eq.symm ▸ (show SlotReverse w U i τ from ⟨gτ,e⟩)⟩⟩
      intro k kw
      obtain ⟨l,kl⟩ := per.defined ia kw
      exact ⟨l,(e l k).mpr kl⟩)
  have rev (i l k : V) : rel U' i l k ↔ rel U i k l := by
    constructor
    · rintro ⟨τ,iτ,lk⟩
      exact (((read i τ).mp iτ).2.2 l k).mp lk
    · intro kl
      obtain ⟨τ,iτ⟩ := total gu (per.types kl).1
      exact ⟨τ,iτ,(((read i τ).mp iτ).2.2 l k).mpr kl⟩
  exact ⟨U',⟨⟨gu⟩,fun i j k l m n kl mn =>
    (per.parent i j l k n m ((rev i k l).mp kl) ((rev j m n).mp mn)).symm⟩,rev⟩


end IU4102.Native
