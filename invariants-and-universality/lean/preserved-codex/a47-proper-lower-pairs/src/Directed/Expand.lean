import Directed.Numbering
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

/-- A total extension of the interval conversion. At a rational boundary
the least admissible closed bin is used. -/
def expand (g : Arithmetic M) (X : Real M) (i : N M) :=
  IU823FO.cut (part X (volume g (S i))) (times (part X (volume g i)) (g.size i))

theorem expandD (g : Arithmetic M) : DrawD (expand g) := by
  intro Γ A X x
  let i := Num.norm (V.last A)
  exact (partD x.up (volumeD g i.s)).cut
    (timesD (partD x.up (volumeD g i)) ((FnV.fixed g.sizePC.inside).call i))

theorem expand_inside (g : Arithmetic M) (X : Real M) : Inside (expand g X) :=
  DrawD.inside (L:=expand g) (expandD g) X

theorem expand_spec (g : Arithmetic M) (X : Real M) (i : N M) :
    expand g X i < g.size i ∧
    plus (times (part X (volume g i)) (g.size i)) (expand g X i) = part X (volume g (S i)) := by
  obtain ⟨h,t⟩ := part_refine X (volume_pos g i) (g.pos i)
  obtain ⟨x,e⟩ := apart h
  rw [e] at t
  rw [expand,volume_step,e,cut_plus]
  exact ⟨(split_lt _ _).resolve_right fun p => nlt (monoR _ p) t,rfl⟩

theorem expand_range (g : Arithmetic M) (X : Real M) : Range g (expand g X) :=
  fun i => (expand_spec g X i).1

theorem expand_numeral (g : Arithmetic M) (X : Real M) (n : N M) :
    numeral g (expand g X) n = part X (volume g n) := by
  have a := expand_inside g X
  apply D.ind (r:=fun i => numeral g (expand g X) i = part X (volume g i)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (numeralD g (FnV.fixed a) i).eq (partD (RV.const X) (volumeD g i))
  · rw [numeral_zero g a,volume_zero]
    exact anti (zle _) (ltS.mp (part_range X (next 0)))
  intro i ih
  rw [numeral_step g a,ih,(expand_spec _ _ _).2]

def number (g : Arithmetic M) (n w : N M) := numeral g (IU823FO.look w) n

theorem number_inside (g : Arithmetic M) (n : N M) : Inside (number g n) := by
  let i := Num.norm (V.root M)
  have h : FnV (base M) (fun z => IU823FO.look (asN M z)) := i.up.look (Num.norm (V.last _))
  exact graph_exists (numeralD g h (Num.const n))

theorem number_injective (a : Word g n i) (b : Word g n j) (h : number g n i = number g n j) :
    i = j :=
  a.1.trans ((tab_same (lookIn _) (lookIn _)
    (numeral_inj (lookIn _) (lookIn _) a.2 b.2 h)).trans b.1.symm)

theorem part_onto (h : i < n) : ∃ X : Real M, part X n = i := by
  let m := times (S (S 1)) n
  have v : 0 < n := llt (zle _) h
  have r : times (S (S 1)) n ≤ pow m := .inr (Cubical.depth_large _)
  have y := ticket_fits v r i (next 0)
  obtain ⟨⟨X,t⟩,p⟩ := binary_spec (y.bound h)
  rw [t,Cubical.number_cyl] at p
  exact ⟨X,part_spec v (by rwa [p])⟩

theorem number_of_expansion (g : Arithmetic M) (n : N M) (X : Real M) :
    number g n (IU823FO.tab n (expand g X)) = part X (volume g n) :=
  let a := expand_inside g X
  (numeral_same g (lookIn _) a (fun _ t => look_tab a t)).trans (expand_numeral g X n)

theorem total_volume (g : Arithmetic M) (n : N M) : totalWords g n = volume g n := by
  have p := counted (wordD g n) (word_bound g n)
  symm
  apply (segment_card (volume g n)).eq
  apply p.map (number_inside g n) (fun _ _ a b => number_injective a b)
  intro i
  constructor
  · intro h
    obtain ⟨X,e⟩ := part_onto h
    exact ⟨_,asWord (expand_inside g X) (fun i _ => expand_range _ X i),
      (number_of_expansion g n X).trans e⟩
  rintro ⟨w,a,rfl⟩
  exact numeral_range (lookIn _) a.2

def radix (g : Arithmetic M) (n : N M) : RankAt g (expand g) n where
  seat := number g n
  internal := number_inside g n
  bound := fun w p => by rw [total_volume];exact numeral_range (lookIn w) p.2
  inj := fun _ _ a b => number_injective a b
  interval := by
    intro w m X h p
    rw [total_volume] at p
    exact number_injective (asWord (expand_inside g X) (fun i _ => expand_range _ X i)) h
      ((number_of_expansion g n X).trans (part_spec (volume_pos g _) p))

theorem packings (g : Arithmetic M) (n k : N M) : Nonempty (Packing g (expand g) n k) :=
  (radix g n).pack k

theorem measure (ad : AD M) (t : Transport g T₀)
    {F : Fn M → Prop} (h : AE (fun X => F (expand g X))) :
    AE (fun X => F (T₀ (expand g X))) :=
  t.ae ad (expandD g) (expand_range g) (packings g) h

end Product

end Directed
