import IU845Response
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w V Y U σ x y z k C coin o q : M}

/-- I crosses k first when one of I's moves exceeds k and no strictly
earlier II move exceeds k. There is no legality restriction on moves. -/
def Crosses (x y k : M) := ∃ i a, At x i a ∧ k ∈ₘ a ∧
  ∀ j b, j ∈ₘ i → At y j b → ¬ k ∈ₘ b
def CrossSet (w x y B : M) := ∀ k, k ∈ₘ B ↔ k ∈ₘ w ∧ Crosses x y k
def Wins (w V x y : M) := ∃ B, CrossSet w x y B ∧ B ∈ₘ V

theorem ZF.crossSet (Z : ZF M) (w x y : M) : ∃ B, CrossSet w x y B := by
  apply Z.sep w (Crosses x y)
  change D (fun v : Fin 1 → M => Crosses x y (v 0))
  unfold Crosses
  by_formula

theorem ZF.crossGame (Z : ZF M) (w V : M) : ∃ A,
    (∀ p, p ∈ₘ A → ∃ x y, Plays w x ∧ Plays w y ∧ OP x y p) ∧
    ∀ x y, Plays w x → Plays w y → (At A x y ↔ Wins w V x y) := by
  obtain ⟨X,hx⟩ := Z.playSpace w
  have d : D (fun v : Fin 2 → M => Wins w V (v 0) (v 1)) := by
    unfold Wins CrossSet Crosses
    by_formula
  obtain ⟨A,ha,e⟩ := Z.relation X X (Wins w V) d
  refine ⟨A,?_,fun x y a b => e x y ((hx x).mpr a) ((hx y).mpr b)⟩
  intro p hp
  obtain ⟨x,y,a,b,t⟩ := ha p hp
  exact ⟨x,y,(hx x).mp a,(hx y).mp b,t⟩

theorem firstImpossible (Z : ZF M) (hw : Omega w) (hv : Free w V)
    (s : Strategy w σ True) (win : ∀ x y, At σ x y → Wins w V y x) : False := by
  obtain ⟨x,y,z,xy,yz,loop⟩ := s.firstLoop Z hw
  have py := (s.1.pair xy).2
  have pz := (s.1.pair yz).2
  obtain ⟨B,hb,bv⟩ := win x y xy
  obtain ⟨D,hd,dv⟩ := win y z yz
  obtain ⟨e,he,ew⟩ := hw.1.1
  obtain ⟨a,za⟩ := Graph.get pz ew
  obtain ⟨T,tv,dis⟩ := hv.tail Z hw a (Graph.pair pz za).2
  obtain ⟨R,hr⟩ := Z.hasInter B D
  apply hv.1.notDisjoint Z tv (hv.1.meet bv dv hr)
  intro k kt kr
  obtain ⟨kb,kd⟩ := (hr k).mp kr
  obtain ⟨_,i,b,yb,kb',left⟩ := (hb k).mp kb
  obtain ⟨_,j,c,zc,kc,right⟩ := (hd k).mp kd
  have iw := (Graph.pair py yb).1
  have jw := (Graph.pair pz zc).1
  rcases Z.prev hw j jw with ej|⟨l,lw,t⟩
  · rw [Z.emptyEq ej he] at zc
    exact dis k kt (Graph.uniq pz zc za ▸ kc)
  rcases Z.compareNat hw i iw l lw with rfl|il|li
  · exact right _ b ((t _).mpr (.inr rfl)) yb kb'
  · exact right i b ((t i).mpr (.inl il)) yb kb'
  · exact left l c li (loop l j c t zc) kc

theorem crossOr (Z : ZF M) (hw : Omega w) (px : Plays w x)
    (growth : ∀ i v, At x i v → Sub i v)
    (le : ∀ i j b v, Succ i j → At z i b → At x j v → Sub b v)
    (kw : k ∈ₘ w) : Crosses x y k ∨ Crosses y z k := by
  have d : D (fun v : Fin 1 → M => ∃ a, At x (v 0) a ∧ k ∈ₘ a) := by
    by_formula
  obtain ⟨S,hs⟩ := Z.sep w (fun i => ∃ a, At x i a ∧ k ∈ₘ a) d
  obtain ⟨n,s,nw⟩ := hw.1.2 k kw
  obtain ⟨v,xv⟩ := Graph.get px nw
  have sn := (hs n).mpr ⟨nw,v,xv,growth n v xv k ((s k).mpr (.inr rfl))⟩
  obtain ⟨i,is',mi⟩ := Z.regular S ⟨n,sn⟩
  obtain ⟨iw,a,xa,ka⟩ := (hs i).mp is'
  by_cases e : ∃ j b, j ∈ₘ i ∧ At y j b ∧ k ∈ₘ b
  · obtain ⟨j,b,ji,yb,kb⟩ := e
    refine .inr ⟨j,b,yb,kb,?_⟩
    intro l c lj zc kc
    have jw := Z.transOmega hw i iw j ji
    have lw := Z.transOmega hw j jw l lj
    obtain ⟨r,t,rw⟩ := hw.1.2 l lw
    obtain ⟨m,xm⟩ := Graph.get px rw
    have ri : r ∈ₘ i := (Z.succ_le hw t j jw lj).elim
      (fun eq => eq.symm ▸ ji) (Z.natTrans hw i iw j ji r)
    exact mi r ri ((hs r).mpr ⟨rw,m,xm,le l r c m t zc xm k kc⟩)
  · exact .inl ⟨i,a,xa,ka,fun j b ji yb kb => e ⟨j,b,ji,yb,kb⟩⟩

theorem secondImpossible (Z : ZF M) (hw : Omega w) (hv : Free w V)
    (s : Strategy w σ False) (win : ∀ x y, At σ x y → ¬ Wins w V x y) : False := by
  obtain ⟨x,y,z,xy,yz,growth,le⟩ := s.secondLoop Z hw
  obtain ⟨B,hb⟩ := Z.crossSet w x y
  obtain ⟨D,hd⟩ := Z.crossSet w y z
  obtain ⟨T,ht⟩ := Z.hasDiff w B
  have tv := (hv.1.diff (fun k h => ((hb k).mp h).1) ht).mpr
    (fun bv => win x y xy ⟨B,hb,bv⟩)
  apply win y z yz
  refine ⟨D,hd,hv.1.up tv ?_ (fun k h => ((hd k).mp h).1)⟩
  intro k kt
  obtain ⟨kw,nb⟩ := (ht k).mp kt
  exact (hd k).mpr ⟨kw,(crossOr Z hw (s.1.pair xy).1 growth le kw).resolve_left
    (fun e => nb ((hb k).mpr ⟨kw,e⟩))⟩

/-- In the model the crossing game would be undetermined for each
free ultrafilter on omega. This bypasses general AD regularity. -/
theorem no_free_ad (Z : ZF M) (hw : Omega w) (ad : AD w) : ¬ Free w V := by
  intro hv
  obtain ⟨A,ha,e⟩ := Z.crossGame w V
  rcases ad A ha with ⟨σ,s,h⟩|⟨σ,s,h⟩
  · exact firstImpossible Z hw hv s fun x y xy =>
      (e y x (s.1.pair xy).2 (s.1.pair xy).1).mp (h x y xy)
  · exact secondImpossible Z hw hv s fun x y xy win =>
      h x y xy ((e x y (s.1.pair xy).1 (s.1.pair xy).2).mpr win)

theorem complete_ad (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hu : UF Y U) : Complete w Y U := by
  by_contra n
  obtain ⟨V,hv⟩ := incomplete_has_free Z hw hu n
  exact no_free_ad Z hw ad hv

theorem zero_one_law (Z : ZF M) (s : Scope w C coin z o Y q) (hu : UF Y U) :
    Complete w Y U ∧ ∃ τ, Indicator z o Y U τ ∧ Probability w o Y τ (fun A => Sub A Y) ∧
      (ExpectedZero w C coin z o Y q τ ↔ RawZero w C coin z Y q τ) := by
  have c := complete_ad Z s.1 s.2.1 hu
  obtain ⟨τ,h⟩ := Z.indicator z o Y U
  exact ⟨c,τ,h,indicator_probability Z s hu c h,zero_expected_iff_raw Z s h⟩
end IU845
