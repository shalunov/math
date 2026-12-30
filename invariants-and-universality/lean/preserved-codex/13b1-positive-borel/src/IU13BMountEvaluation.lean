import IU13BMountGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G D f g x y a b A J U V W : M.obj}

theorem Local.domain (l : Local M Q) (b : Bounds M Q) (fq : M.mem f Q)
    (k : M.mem κ Q) (m : M.Map f D Q) (s : M.sub D κ) : M.mem D Q := by
  obtain ⟨B,bq,fb,t⟩ := b _ fq
  obtain ⟨d,dq,e⟩ := l.domains _ k _ bq _ fq
  have eq : D = d := by
    apply M.laws.ext
    intro i
    rw [e]
    constructor
    · intro iD
      exact ⟨s _ iD,_,edge_mem t fb (m.2 _ iD).2,(m.2 _ iD).2⟩
    rintro ⟨_,_,_,p⟩
    exact (pair_domain m p).1
  exact eq.symm ▸ dq

namespace Plane
variable (p : Plane M Q κ Λ E F H T R P G)
include p

theorem by_rows (al : M.mem a Λ) (v : FixedImage M Q κ G a U V)
    (bl : M.mem b Λ) (fq : M.mem f Q) (gq : M.mem g Q) (mf : M.Map f D Q) (mg : M.Map g D Q)
    (dk : M.sub D κ) (ad : M.atPair E D A) (ba : M.mem b A)
    (e : ∀ i, M.mem i D → M.atPair U (M.app f i) (M.app g i)) :
    M.atPair V (ev M G f b) (ev M G g b) := by
  have d := p.loc.domain p.bounds fq p.crit mf dk
  obtain ⟨s,sq,ms,sf⟩ := p.loc.pairs p.bounds d fq fq mf mf
  obtain ⟨t,tq,mt,tf⟩ := p.loc.pairs p.bounds d fq gq mf mg
  obtain ⟨w,wq,mw,wf⟩ := p.loc.pairs p.bounds d sq tq ms mt
  have value i (hi : M.mem i D) : M.app w i = M.ordered (M.app f i) (M.app g i) := by
    rw [wf _ hi,sf _ hi,tf _ hi]
    rfl
  have l : Entry M Q κ Λ E f b := ⟨fq,bl,_,_,⟨dk,LevyGraph.of_map mf⟩,ad,ba⟩
  have r : Entry M Q κ Λ E g b := ⟨gq,bl,_,_,⟨dk,LevyGraph.of_map mg⟩,ad,ba⟩
  have k : Entry M Q κ Λ E w b := ⟨wq,bl,_,_,⟨dk,LevyGraph.of_map mw⟩,ad,ba⟩
  change M.mem (M.ordered _ _) V
  rw [←p.ordered l r d dk ad ba mf mg wq mw value]
  exact p.into_fixed al v k mw (fun i hi => (value i hi).symm ▸ e i hi)

theorem image_pair (al : M.mem a Λ) (v : FixedImage M Q κ G a U V)
    (x' : FixedImage M Q κ G a x f) (y' : FixedImage M Q κ G a y g) (xy : M.atPair U x y) :
    M.atPair V f g := by
  obtain ⟨l,lq,ml,h,_,rfl,e⟩ := x'
  obtain ⟨r,rq,mr,k,_,rfl,u⟩ := y'
  rw [←map_at p.map e,←map_at p.map u]
  apply p.by_rows al v al lq rq ml mr (fun _ i => i) p.full al
  intro i ik
  rw [map_at ml (h _ ik),map_at mr (k _ ik)]
  exact xy

/-- The evaluation rule at a seed, proved directly from the raw
membership graph. No elementary constant embedding is required. -/
theorem seed_pair (al : M.mem a Λ) (v : FixedImage M Q κ G a f V)
    (term' : Entry M Q κ Λ E f b) (d : M.mem g Q) (id' : M.Map g κ κ)
    (same : ∀ i, M.mem i κ → M.app g i = i) (read : ev M G g b = b) :
    M.atPair V b (ev M G f b) := by
  obtain ⟨D,A,r,ad,ba⟩ := term'.2.2
  have mf := r.2.map
  have dq := p.loc.domain p.bounds term'.1 p.crit mf r.1
  obtain ⟨l,lq,ml,sub,u⟩ := p.loc.restrict dq p.crit d id' r.1 (fun _ i => (id'.2 _ (r.1 _ i)).1)
  have m : M.Map l D Q := ⟨ml.1,fun _ i => ⟨p.loc.trans _ p.crit _ (ml.2 _ i).1,(ml.2 _ i).2⟩⟩
  have k : M.Map g κ Q := ⟨id'.1,fun _ i => ⟨p.loc.trans _ p.crit _ (id'.2 _ i).1,(id'.2 _ i).2⟩⟩
  have t : Entry M Q κ Λ E l b := ⟨lq,term'.2.1,D,A,⟨r.1,LevyGraph.of_map m⟩,ad,ba⟩
  have w := triple_in term'.2.1 term'.2.1 term'.2.1
  obtain ⟨x,_,ix,eq⟩ := p.cube.realize (p.cube.meet w (p.cube.valid w 0 t)
    (p.atomic w 0 0 t (p.total d k term'.2.1) true)) w
  have lb : ev M G l b = b := (show ev M G l b = ev M G g b from
    eq.mpr (map_at id' (sub _ ix)).symm).trans read
  have h := p.by_rows al v term'.2.1 lq term'.1 m mf r.1 ad ba (by
    intro i hi
    rw [u _ hi,same _ (r.1 _ hi)]
    exact (mf.2 _ hi).2)
  rwa [lb] at h

end Plane
end IU13B1.Neeman
