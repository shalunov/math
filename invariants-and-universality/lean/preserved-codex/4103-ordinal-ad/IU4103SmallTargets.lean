import IU4103Stages
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

theorem succOrd {x y : V} (ox : ord x) (s : succ x y) : ord y := by
  constructor
  · intro i hi j hj
    exact (s j).mpr (.inl (subOfLe ox ((s i).mp hi) j hj))
  · intro i hi
    exact transOfLe ox ((s i).mp hi)

theorem omegaMembers (H : ZF V) {w : V} (hw : omega w) : ∀ i, i ∈ w → ord i := by
  obtain ⟨D,h⟩ := sep H w ord (ordF 0) (fun _ => w) (by intro; simp only [ordS,push])
  have ind : induct D := by
    constructor
    · obtain ⟨z,zw,v⟩ := hw.1.1
      exact ⟨z,(h z).mpr ⟨zw,fun _ k => (v _ k).elim,fun _ k => (v _ k).elim⟩,v⟩
    · intro x hx
      obtain ⟨xw,ox⟩ := (h x).mp hx
      obtain ⟨y,yw,s⟩ := hw.1.2 x xw
      exact ⟨y,(h y).mpr ⟨yw,succOrd ox s⟩,s⟩
  exact fun i hi => ((h i).mp (hw.2 D ind i hi)).2

def highCut (W S b k v : V) := ∃ f, val W k f ∧ sup f S v ∧ b ∈ v
def best (W S b n : V) := ∃ c, (c = b ∨ ∃ k, k ∈ n ∧ highCut W S b k c) ∧
  ∀ k v, k ∈ n → highCut W S b k v → sub v c
def highCutF (W S b k v : Nat) : F :=
  (ex (both (valF (W+1) (k+1) 0) (both (supF 0 (S+1) (v+1)) (.mem (b+1) (v+1)))))

theorem highCutS (s : Nat → V) (W S b k v : Nat) :
    sat (highCutF W S b k v) s ↔ highCut (s W) (s S) (s b) (s k) (s v) := by
  simp only [highCutF,highCut,exS,andS,valS,supS,sat,push]

def bestF (W S b n : Nat) : F :=
  (ex (both (alt (.eq 0 (b+1)) (ex (both (.mem 0 (n+2)) (highCutF (W+2) (S+2) (b+2) 0 1)))) (.all (.all (.imp (.mem 1 (n+3)) (.imp (highCutF (W+3) (S+3) (b+3) 1 0) (subF 0 2)))))))

theorem bestS (s : Nat → V) (W S b n : Nat) :
    sat (bestF W S b n) s ↔ best (s W) (s S) (s b) (s n) := by
  simp only [bestF,best,exS,andS,orS,sat,highCutS,subS,push]


theorem highOrd {θ W S b k v t : V} (ht : ord t)
    (g : ∀ n f, val W n f → graph f (el θ) (fun y => le y t))
    (h : highCut W S b k v) : ord v := by
  obtain ⟨f,m,s,_⟩ := h
  exact ordSup ht (g _ _ m) s

theorem highUnique (H : ZF V) {W S b w k u v : V} (hw : fam W (el w))
    (h : highCut W S b k u) (l : highCut W S b k v) : u = v := by
  obtain ⟨f,kf,s,_⟩ := h
  obtain ⟨r,kr,p,_⟩ := l
  have fr := unique hw kf kr
  subst r
  exact ext H fun i => (s i).trans (p i).symm

theorem finiteBest (H : ZF V) {θ W w b t : V} (S : V) (ht : ord t) (hb : b ∈ t)
    (hw : omega w) (gW : fam W (el w))
    (g : ∀ n f, val W n f → graph f (el θ) (fun y => le y t)) :
    ∀ n, n ∈ w → best W S b n := by
  obtain ⟨D,d⟩ := sep H w (best W S b) (bestF 1 2 3 0)
    (push W (push S (fun _ => b))) (by intro; simp only [bestS,push])
  have ind : induct D := by
    constructor
    · obtain ⟨z,zw,v⟩ := hw.1.1
      exact ⟨z,(d z).mpr ⟨zw,b,.inl rfl,fun i _ iz => (v i iz).elim⟩,v⟩
    · intro n hn
      obtain ⟨nw,c,cand,maxc⟩ := (d n).mp hn
      obtain ⟨m,mw,s⟩ := hw.1.2 n nw
      have oc : ord c := by
        rcases cand with eq|⟨_,_,l⟩
        · exact eq.symm ▸ ordMember ht hb
        · exact highOrd ht g l
      have keep : c = b ∨ ∃ k, k ∈ m ∧ highCut W S b k c := by
        rcases cand with eq|⟨k,hk,q⟩
        · exact .inl eq
        · exact .inr ⟨k,(s k).mpr (.inl hk),q⟩
      refine ⟨m,(d m).mpr ⟨mw,?_⟩,s⟩
      by_cases new : ∃ v, highCut W S b n v
      · obtain ⟨v,hv⟩ := new
        have ov := highOrd ht g hv
        rcases compareOrd H ov oc with l|l
        · refine ⟨c,keep,?_⟩
          intro k z km h
          rcases (s k).mp km with kn|e
          · exact maxc k z kn h
          · subst k
            exact (highUnique H gW hv h) ▸ subOfLe oc l
        · refine ⟨v,.inr ⟨n,(s n).mpr (.inr rfl),hv⟩,?_⟩
          intro k z km h
          rcases (s k).mp km with kn|e
          · exact fun i iz => ov.1 _ l i (maxc k z kn h i iz)
          · subst k
            have vz := highUnique H gW hv h
            subst z
            exact fun _ a => a
      · refine ⟨c,keep,?_⟩
        intro k z km h
        rcases (s k).mp km with kn|e
        · exact maxc k z kn h
        · subst k
          exact (new ⟨z,h⟩).elim
  exact fun n nw => ((d n).mp (hw.2 D ind n nw)).2

theorem capStops {W B b S w : V} (gB : fam B (el w))
    (cap : ∀ m U f, val B m U → val W m f → boundedOn f U b)
    (n : V) (later : ∀ m U, sub n m → val B m U → sub S U)
    {k v : V} (kw : k ∈ w) (nk : sub n k) (q : highCut W S b k v) : b ∈ b := by
  obtain ⟨f,kf,s,bv⟩ := q
  obtain ⟨i,y,h,iy,by'⟩ := (s b).mp bv
  obtain ⟨U,kU⟩ := total gB kw
  exact cap k U f kU kf i y (later k U nk kU _ h) iy b by'

/-- For a small no-maximum target the high part of the combined cut is
already attained at one internally finite stage. No choice of stage
witnesses is made across targets. -/
theorem smallTargetAttained (H : ZF V) {θ W w b t B S j h v : V}
    (ht : ord t) (hb : b ∈ t) (hw : omega w) (gW : fam W (el w))
    (g : ∀ n f, val W n f → graph f (el θ) (fun y => le y t))
    (gB : fam B (el w)) (cap : ∀ m U f, val B m U → val W m f → boundedOn f U b)
    (stop : ∃ n, n ∈ w ∧ ∀ m U, sub n m → val B m U → sub S U)
    (gh : graph h (el θ) (fun y => le y b))
    (gj : graph j (el θ) (fun y => le y t))
    (eqn : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (q : sup j S v) (bv : b ∈ v) : ∃ k, highCut W S b k v := by
  obtain ⟨n,nw,later⟩ := stop
  obtain ⟨c,cand,maxc⟩ := finiteBest H S ht hb hw gW g n nw
  have bc : sub b c := by
    rcases cand with e|⟨k,_,u⟩
    · subst c; exact fun _ p => p
    · have oc := highOrd ht g u
      obtain ⟨_,_,_,k'⟩ := u
      exact oc.1 _ k'
  have vc : sub v c := by
    intro x xv
    obtain ⟨i,y,si,iy,xy⟩ := (q x).mp xv
    rcases ((((eqn i y).mp iy).2 x).mp xy).2 with ⟨z,iz,xz⟩|⟨k,f,z,kf,iz,bz,xz⟩
    · exact bc _ (subOfLe (ordMember ht hb) (typed gh iz).2 _ xz)
    · obtain ⟨r,s,_⟩ := supExists H ht (g k f kf) S
      have kr : highCut W S b k r := ⟨f,kf,s,(s b).mpr ⟨i,z,si,iz,bz⟩⟩
      have kw : k ∈ w := (typed gW kf).1
      have ok := omegaMembers H hw k kw
      rcases compareOrd H (omegaMembers H hw n nw) ok with nk|kn
      · have bb := capStops gB cap n later kw (subOfLe ok nk) kr
        exact (asymm H bb bb).elim
      · exact maxc _ _ kn kr x ((s x).mpr ⟨i,z,si,iz,xz⟩)
  rcases cand with eq|⟨k,_,m⟩
  · subst c
    exact (asymm H (vc b bv) (vc b bv)).elim
  have cv : sub c v := by
    obtain ⟨f,kf,s,_⟩ := m
    intro x xc
    obtain ⟨i,y,si,iy,xy⟩ := (s x).mp xc
    have gt := g k f kf
    have yt := (typed gt iy).2
    have oy : ord y := yt.elim (ordMember ht) (fun e => e.symm ▸ ht)
    rcases compareOrd H oy (ordMember ht hb) with yb|by'
    · exact (ordSup ht gj q).1 b bv _ (subOfLe (ordMember ht hb) yb _ xy)
    · obtain ⟨z,iz⟩ := total gj (typed gt iy).1
      exact (q x).mpr ⟨i,z,si,iz,(((eqn i z).mp iz).2 x).mpr
        ⟨subOfLe ht yt x xy,.inr ⟨k,f,y,kf,iy,by',xy⟩⟩⟩
  have eq := ext H fun x => Iff.intro (cv x) (vc x)
  exact ⟨k,eq ▸ m⟩
end IU4103
