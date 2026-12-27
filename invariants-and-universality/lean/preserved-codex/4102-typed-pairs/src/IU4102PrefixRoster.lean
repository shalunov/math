import IU4102TreeReindex
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def SimplePrefix (E J u : V) : Prop :=
  ∀ i, i ∈ u → ∀ f, val J i f → DistinctNodes E i f

def SlotMatch (w E J J' i τ : V) : Prop :=
  maps τ w w ∧ ∀ k l, val τ k l ↔ SameNode E J J' i k l

def slotMatchF (w E J J' i τ : Nat) : F :=
  both (mapsF τ w w) (.all (.all (iffF (valF (τ+2) 1 0)
    (sameNodeF (E+2) (J+2) (J'+2) (i+2) 1 0))))

theorem slotMatchS (s : Nat → V) (w E J J' i τ : Nat) :
    sat (slotMatchF w E J J' i τ) s ↔
      SlotMatch (s w) (s E) (s J) (s J') (s i) (s τ) := by
  simp only [slotMatchF,SlotMatch,andS,mapsS,sat,iffS,valS,sameNodeS,push]

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.nodeUnique (H : ZF V) (dist : SimplePrefix E J' u)
    (iu : i ∈ u) (kl : SameNode E J J' i k l) (km : SameNode E J J' i k m) :
    l = m := by
  obtain ⟨f,g,x,y,jf,jg,kx,ly,e⟩ := kl
  obtain ⟨z,mz⟩ := total (dgm.bank.typedAt dgm.right jg) (dgm.extent km).2.2
  have eq := towerEquiv H dgm.rows dgm.ladders dgm.height (.inl (typed dgm.leval.1 jf).1)
  exact dist i iu g jg l m y z ly mz (eq.2.2 y x z (eq.2.1 x y e)
    ((dgm.readNode jf jg kx mz).mp km))

theorem ReadDiagrams.matchSlots (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ua : sub u a) (s : SimplePrefix E J u) (t : SimplePrefix E J' u) (same : meet R u D D') :
    ∃ U, SlotBank w u U ∧ ∀ i k l, rel U i k l ↔ i ∈ u ∧ SameNode E J J' i k l := by
  obtain ⟨U,gu,read⟩ := codedGraph (A := el u) (T := SlotPermutation w) H
    ⟨u,fun _ => Iff.rfl⟩ (SlotMatch w E J J') (slotMatchF 2 3 4 5 1 0)
    (push w (push E (push J fun _ => J'))) (by intros; simp only [slotMatchS,push])
    (by
      intro i iu
      obtain ⟨cov,inv⟩ := (dgm.cuts data (ua i iu)).mp (same i iu)
      obtain ⟨τ,gτ,eτ⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
        (SameNode E J J' i) (sameNodeF 2 3 4 5 1 0) (push E (push J (push J' fun _ => i)))
        (by intros; simp only [sameNodeS,push]) (by
          intro k kw
          obtain ⟨l,kl⟩ := cov k kw
          exact ⟨l,(dgm.extent kl).2.2,fun m =>
            ⟨fun km => dgm.nodeUnique H t iu km kl,fun eq => eq.symm ▸ kl⟩⟩)
      have e (k l : V) : val τ k l ↔ SameNode E J J' i k l :=
        (eτ k l).trans (and_iff_right_of_imp fun kl => (dgm.extent kl).2.1)
      refine ⟨τ,⟨gτ,?_,?_⟩,fun σ => ⟨fun h => graphValUnique H h.1 gτ fun k l =>
        (h.2 k l).trans (e k l).symm,fun eq => eq.symm ▸ (show SlotMatch w E J J' i τ from ⟨gτ,e⟩)⟩⟩
      · intro k m l kl ml
        exact dgm.swap.nodeUnique H s iu (dgm.symm H ((e k l).mp kl)) (dgm.symm H ((e m l).mp ml))
      · intro l lw
        obtain ⟨k,lk⟩ := inv l lw
        exact ⟨k,(e k l).mpr (dgm.swap.symm H lk)⟩)
  refine ⟨U,⟨gu⟩,?_⟩
  intro i k l
  constructor
  · rintro ⟨τ,iτ,kl⟩
    obtain ⟨iu,_,eq⟩ := (read i τ).mp iτ
    exact ⟨iu,(eq k l).mp kl⟩
  · rintro ⟨iu,kl⟩
    obtain ⟨τ,iτ⟩ := total gu iu
    exact ⟨τ,iτ,(((read i τ).mp iτ).2.2 k l).mpr kl⟩


end IU4102.Native
