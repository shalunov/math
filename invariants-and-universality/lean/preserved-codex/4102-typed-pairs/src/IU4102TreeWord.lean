import IU4102TreeAction
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def treeLocationF (w L W i p n r k : Nat) : F :=
  ex (ex (both (relF (L+2) (i+2) (n+2) (r+2)) (both (physicalPrefixF (w+2) (p+2) (n+2) 1)
    (both (valF (W+2) (r+2) 0) (valF 0 1 (k+2))))))

theorem treeLocationS (s : Nat → V) (w L W i p n r k : Nat) :
    sat (treeLocationF w L W i p n r k) s ↔
      PhysicalLocation (s w) (s L) (s W) (s i) (s p) (s n) (s r) (s k) := by
  simp only [treeLocationF,PhysicalLocation,exS,andS,relS,physicalPrefixS,valS,push]

def MovedWord (w L W U i p n t : V) : Prop :=
  ∃ r k l e, PhysicalLocation w L W i p n r k ∧ rel U r k l ∧ val W r e ∧ val e t l

def movedWordF (w L W U i p n t : Nat) : F :=
  ex (ex (ex (ex (both (treeLocationF (w+4) (L+4) (W+4) (i+4) (p+4) (n+4) 3 2)
    (both (relF (U+4) 3 2 1) (both (valF (W+4) 3 0) (valF 0 (t+4) 1)))))))

theorem movedWordS (s : Nat → V) (w L W U i p n t : Nat) :
    sat (movedWordF w L W U i p n t) s ↔
      MovedWord (s w) (s L) (s W) (s U) (s i) (s p) (s n) (s t) := by
  simp only [movedWordF,MovedWord,exS,andS,treeLocationS,relS,valS,push]

theorem AddressTrees.wordBank (trees : AddressTrees w a L W) (ia : i ∈ a) :
    PhysicalWordBank w L i W := by
  refine ⟨trees.words.distinct,?_⟩
  intro n r k nr nk
  obtain ⟨e,re,ge,_⟩ := trees.words.slots i n r k ia nr nk
  exact ⟨e,re,ge⟩

theorem AddressTrees.decode (trees : AddressTrees w a L W) (ia : i ∈ a)
    (nr : rel L i n r) (nk : succ n k) (re : val W r e) :
    graph e (fun t => maps t k w) (el w) ∧ onto e (el w) ∧ inj e := by
  obtain ⟨b,rb,data⟩ := trees.words.slots i n r k ia nr nk
  exact (trees.words.distinct r b e rb re) ▸ data

theorem AddressTrees.locate (H : ZF V) (trees : AddressTrees w a L W) (ia : i ∈ a)
    (gp : maps p w w) (nr : rel L i n r) (nw : n ∈ w) :
    ∃ k, k ∈ w ∧ PhysicalLocation w L W i p n r k := by
  obtain ⟨d,dw,nd⟩ := trees.nats.1.2 n nw
  obtain ⟨e,re,ge,_⟩ := trees.words.slots i n r d ia nr nd
  obtain ⟨t,pt⟩ := pastExists H p d
  obtain ⟨k,tk⟩ := total ge (pastMaps gp ((omegaOrd H trees.nats).1 d dw) pt)
  exact ⟨k,(typed ge tk).2,t,e,nr,⟨d,dw,nd,pt⟩,re,tk⟩

theorem AddressTrees.moved (H : ZF V) (trees : AddressTrees w a L W)
    (per : SlotBank w a U) (ia : i ∈ a) (li : lim i) (gp : maps p w w) (nw : n ∈ w) :
    ∃ t, MovedWord w L W U i p n t := by
  obtain ⟨r,nr⟩ := (trees.spaced.omegaSlots i ia li n).mpr nw
  obtain ⟨k,kw,pk⟩ := trees.locate H ia gp nr nw
  have ra := trees.height.1 i ia r (ladderRankBelow trees.ladders nr)
  obtain ⟨l,kl⟩ := per.defined ra kw
  obtain ⟨d,_,nd⟩ := trees.nats.1.2 n nw
  obtain ⟨e,re,_,oe,_⟩ := trees.words.slots i n r d ia nr nd
  obtain ⟨t,tl⟩ := oe l (per.types kl).2.2
  exact ⟨t,r,k,l,e,pk,kl,re,tl⟩

theorem AddressTrees.wordType (trees : AddressTrees w a L W) (ia : i ∈ a)
    (nd : succ n d) (wt : MovedWord w L W U i p n t) : maps t d w := by
  obtain ⟨_,_,_,_,⟨_,_,nr,_⟩,_,re,tl⟩ := wt
  exact (typed (trees.decode ia nr nd re).1 tl).1

theorem AddressTrees.wordUnique (H : ZF V) (trees : AddressTrees w a L W)
    (per : SlotBank w a U) (ia : i ∈ a) (nw : n ∈ w)
    (wt : MovedWord w L W U i p n t) (wh : MovedWord w L W U i p n h) : t = h := by
  obtain ⟨r,k,l,e,pk,kl,re,tl⟩ := wt
  obtain ⟨r',k',l',e',pk',kl',re',hl⟩ := wh
  obtain ⟨er,ek⟩ := physicalLocationUnique H trees.nats trees.ladders (trees.wordBank ia) pk' pk
  subst r'; subst k'
  have ee := trees.words.distinct r e' e re' re
  have el' := per.single kl' kl
  subst e'; subst l'
  obtain ⟨_,_,nr,_,_,_⟩ := pk
  obtain ⟨d,_,nd⟩ := trees.nats.1.2 n nw
  exact (trees.decode ia nr nd re).2.2 t h l tl hl


end IU4102.Native
