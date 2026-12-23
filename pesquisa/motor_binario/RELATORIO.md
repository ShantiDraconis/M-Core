# Motor binário de preenchimento: teste nos bloqueios (2026-12-23)

**Estado da frente (para esse uso): REFUTED.**

- Bloqueios testados: 53 enunciados distintos (de 67 bloqueios com lacuna demonstrativa), nos lados P e ¬P.
- Alvo: motor fechou 2, linha de base fechou 3 (de 106 arquivos).
- Calibração (teoremas já provados, prova escondida): motor 2, linha de base 16 de 60; só o motor: 0, só a linha de base: 14.
- Calibração só com teoremas escritos no repo: motor 0, linha de base 0 de 41.
- Os aceitos do alvo (B1, B4, B9) já eram teoremas do kernel com outro nome; lacunas novas preenchidas: 0.
- Candidatos aceitos pelo kernel: motor 3+8 (alvo+calibração), linha de base 4+63.

## Corpus em bits

- 33.562.496 bits (4.195.312 bytes) das fontes dos 202 módulos; sha256 `02cc0e0363b84a907c4ae3d84c82eee2f77a0a03196874b777b18eb7c49a2eae`.
- O corpus de 17.104.656 bits citado na proposta não está registrado no repositório.
- Espectro: períodos dominantes [4.0, 2.667, 8.0, 2.0, 1048576.0] bits, a estrutura do byte UTF-8.
- Teste posicional (sem comentários, mesmo comprimento, abertos contra outras definições): AUC {'fracao_uns': 0.5206, 'entropia_bit': 0.5206, 'corrida_media': 0.3954, 'razao_zlib': 0.5786, 'comprimento_bits': 0.4991}. Perto de 0,5 quer dizer que um enunciado aberto não deixa marca própria nos bits.

## Vereditos por braço

- alvo: motor {'rejeitado_elaboracao': 1693, 'aceito': 3}; linha de base {'rejeitado_elaboracao': 1692, 'aceito': 4}
- calibracao: motor {'rejeitado_elaboracao': 946, 'vazamento': 6, 'aceito': 8}; linha de base {'vazamento': 101, 'rejeitado_elaboracao': 796, 'aceito': 63}
