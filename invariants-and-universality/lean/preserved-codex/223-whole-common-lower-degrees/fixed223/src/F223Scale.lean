import F223Rect
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}

def widen (l : N M) (f : Fn M) (i : N M) := stretch (f i) l

theorem widen_in (u : Inside f) (l : N M) : Inside (widen l f) :=
  graph_exists (stretchD ((FnV.fixed u).call (Num.norm (V.root _))) (Num.const _))

theorem ranges (u : Inside f) : SeqDef M (fun i a => a < f i) :=
  fun i a => a.lt ((FnV.fixed u).call i)

theorem stretch_range (m l : N M) :
    IU821FO.Card (Copies (fun a => a < m) l) (stretch m l) :=
  copy_count (fun a => a.lt (Num.const _)) (range_card _) _

theorem rect_widen (ad : AD M) (e : LocalPred M X) (h : Bounded X)
    (u : Inside f) (v : Inside g) (a : IU821FO.Card (Rect X f g) m) (l : N M) :
    IU821FO.Card (Rect X (widen l f) g) (stretch m l) := by
  have b := rect_card e h (widen_in u l) v
  have t := copy_count (rectD e u v) a l
  suffices w : count (Rect X (widen l f) g) = stretch m l by rwa [←w]
  apply anti
  · obtain ⟨r,j⟩ := uniform ad e (ranges (widen_in u l)) (fibresD (P:=fun i a => a < f i) (ranges u) l)
      (fun i _ => (embeds_iff (range_card _) (stretch_range _ _)).mpr (refl _))
    let bck := fun i => IU821FO.row M r (lo i) (lo (hi i))
    let map := fun i => cp (cp (lo i) (cp (lo (bck i)) (hi (hi i)))) (hi (bck i))
    have d : Inside map := by
      let k := Num.norm (V.root M)
      let z := (rowD (V.const r) k.lo).call k.hi.lo
      exact graph_exists ((k.lo.cp (z.lo.cp k.hi.hi)).cp z.hi)
    apply b.le t d
    · intro i s
      have k := unpack ((j _ s.1).1 _ s.2.1)
      exact ⟨_,_,rfl,by simp only [Rect,lo_cp,hi_cp]; exact ⟨s.1,k.2.1,s.2.2⟩,k.2.2⟩
    intro i k s w z
    obtain ⟨p,q⟩ := cp_inj z
    obtain ⟨c,y⟩ := cp_inj p
    obtain ⟨aa,bb⟩ := cp_inj y
    have r₀ : bck i = bck k :=
      (unpair _).symm.trans ((congr (congrArg cp aa) q).trans (unpair _))
    unfold bck at r₀
    rw [c] at r₀
    have x := s.2.1
    rw [c] at x
    exact pack_eq c ((j _ w.1).2 _ _ x w.2.1 r₀) bb
  obtain ⟨r,j⟩ := uniform ad e (fibresD (P:=fun i a => a < f i) (ranges u) l) (ranges (widen_in u l))
    (fun i _ => (embeds_iff (stretch_range _ _) (range_card _)).mpr (refl _))
  let map := fun i => cp (lo (lo i)) (cp
    (IU821FO.row M r (lo (lo i)) (cp (lo (hi (lo i))) (hi i))) (hi (hi (lo i))))
  have d : Inside map := by
    let k := Num.norm (V.root M)
    let z := (rowD (V.const r) k.lo.lo).call (k.lo.hi.lo.cp k.hi)
    exact graph_exists (k.lo.lo.cp (z.cp k.lo.hi.hi))
  apply t.le b d
  · rintro _ ⟨i,k,rfl,s,y⟩
    simp only [map,Rect,lo_cp,hi_cp]
    exact ⟨s.1,(j _ s.1).1 _ ⟨_,_,rfl,s.2.1,y⟩,s.2.2⟩
  rintro _ _ ⟨i,k,rfl,s,y⟩ ⟨i',k',rfl,s',y'⟩ z
  simp only [map,lo_cp,hi_cp] at z
  obtain ⟨a,b⟩ := cp_inj z
  obtain ⟨c,p⟩ := cp_inj b
  rw [a] at c
  have q := s.2.1
  rw [a] at q
  obtain ⟨v,w⟩ := cp_inj ((j _ s'.1).2 _ _ ⟨_,_,rfl,q,y⟩ ⟨_,_,rfl,s'.2.1,y'⟩ c)
  rw [pack_eq a v p,w]

theorem square_widen (ad : AD M) (e : LocalPred M X) (h : Bounded X)
    (u : Inside f) (a : IU821FO.Card (Rect X f f) m) (l : N M) :
    IU821FO.Card (Rect X (widen l f) (widen l f)) (stretch m (plus l l)) := by
  rw [stretch_assoc]
  exact rect_widen ad e h u (widen_in u l) (turn_card (rect_widen ad e h u u a l)) l

end IU223FO.Fixed
