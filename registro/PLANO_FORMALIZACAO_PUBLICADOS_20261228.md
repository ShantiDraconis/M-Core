# Plano de formalização dos teoremas publicados que fecham raízes (28/12/2026)

Pedido: "Portar para o kernel" (22:01) e formalizar em público o que não tem formalização (22:02).
Base: pino Lean 4.35.0 / Mathlib 56a005855ea1. "Na Mathlib" = existe no pino; "falta" = não existe.
Nada aqui é prova; cada item só conta quando compilar no pino com replay no consumidor original.

## 1. von Koch (raiz 1737) — `RH ⟺ |ψ(x) − x| ≤ C √x log² x`

- **⟸ (cota ⇒ RH): feito**, PR #404 (`ATK.VonKoch.rh_de_cota`).
- **⟹ (RH ⇒ cota): falta.** Rota padrão (Davenport, cap. 17–18):
  1. Contagem local de zeros: `#{ρ : |Im ρ − T| ≤ 1} = O(log T)` (Jensen em discos; na Mathlib há
     a fórmula de Jensen e a ordem de crescimento de ζ só parcialmente). **Falta.**
  2. Cota de `ζ'/ζ(s) = Σ_{|γ−t|≤1} 1/(s−ρ) + O(log t)` em `−1 ≤ σ ≤ 2` (fatoração de Hadamard ou
     Borel–Carathéodory). **Falta.**
  3. Fórmula de Perron truncada para `ψ` com erro `O(x log² x / T)`. Na Mathlib há a transformada
     de Mellin e integrais de contorno em retângulos; a fórmula de Perron em si **falta**.
  4. Deslocar o contorno até `σ = −1` e somar resíduos: `ψ(x) = x − Σ_{|γ|<T} x^ρ/ρ + erro`. **Falta.**
  5. Sob RH, `|Σ_{|γ|<T} x^ρ/ρ| ≤ √x Σ 1/|ρ| = O(√x log² T)`; com `T = √x` fecha a cota.
  Estimativa: é o núcleo analítico do teorema dos números primos com erro; o projeto PNT+ (Lean)
  cobre parte das etapas 1–4 e pode ser portado sob Apache 2.0, conferindo versão e licença.

## 2. Rodgers–Tao (raiz 1443) — `Λ ≥ 0`

Decomposição do artigo (Forum Math. Pi 2020):
1. `H_t(z) = ∫ e^{tu²} Φ(u) cos(zu) du` e o fluxo de calor; `H_0 = ξ/8` (Mathlib tem Jacobi theta e
   a transformada de Fourier, não tem `Φ` nem `H_t`). **Falta, autocontido.**
2. Propriedades de `Φ` (positividade, decaimento super-exponencial). **Falta, autocontido.**
3. Dinâmica dos zeros de `H_t` (equação de movimento tipo Calogero) para `t < 0` sob a hipótese
   `Λ < 0`. **Falta.**
4. Contagem de zeros de `H_t` e equidistribuição local (análogo de Riemann–von Mangoldt). **Falta.**
5. Argumento de "relaxação ao equilíbrio" que dá a contradição. **Falta.**
Começo pelos itens 1 e 2 (analíticos, sem teoria de zeros).

## 3. Modularidade (raiz 1145), Darmon–Merel (937), Gross–Zagier–Kolyvagin (bsdB6)

São programas de vários anos. O que existe na Mathlib e o que falta:

| Peça | Na Mathlib | Falta |
| --- | --- | --- |
| Curvas de Weierstrass, grupo de pontos, redução, `L`-função formal (`WeierstrassCurve.LFunction`) | sim | continuação analítica de `L(E,s)` |
| Formas modulares de nível `Γ₀(N)`, expansão q, `L`-função de forma modular com equação funcional | sim | operadores de Hecke, newforms, Eichler–Shimura |
| Representações de Galois de curvas e de formas | não | tudo |
| Teoremas de levantamento modular (Taylor–Wiles, Breuil–Conrad–Diamond–Taylor) | não | tudo (o projeto FLT de Buzzard está construindo parte disto) |
| Pontos de Heegner, alturas de Néron–Tate, sistemas de Euler de Kolyvagin | não | tudo |
| Darmon–Merel (`x^n + y^n = 2z^n` e `x^n + y^n = z^2, z^3`): método modular + Mazur + nível de Ribet | não | tudo |

Ordem sugerida: acompanhar o projeto FLT (Lean) e portar as peças que ele publicar (representações
de Galois, levantamento modular); só depois Darmon–Merel, que usa a mesma máquina. GZK depende de
alturas e pontos de Heegner, que não têm base nenhuma hoje.

## 4. Não portáveis

- **1277 Platt–Trudgian, 1278 janela Arb:** cálculos numéricos de zeros até `3·10¹²`; não cabem no
  kernel e seguem como certificados externos.

Enviar qualquer parte para a Mathlib oficial é publicação externa e depende do sim do Tiago.
